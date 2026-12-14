module

public import Cayley.Checker.Tree
public meta import Lean.Elab.Command
public meta import Lean.AddDecl
public meta import CayleySearch

/-!
# Certifying the projective search

A worker searches one piece at a time. It submits small trees to the kernel
using reflexivity, then joins the resulting theorems with `certified_split`.
Only the propositions about the pieces need to be exported.
-/

namespace Cayley.Kernel

open Lean Elab Cayley.Checker

meta section

private def intE : Int → Expr
  | .ofNat n => mkApp (mkConst ``Int.ofNat) (mkRawNatLit n)
  | .negSucc n => mkApp (mkConst ``Int.negSucc) (mkRawNatLit n)

private def listIntE (l : List Int) : Expr :=
  l.foldr (fun x acc => mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``Int) (intE x) acc)
    (mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``Int))

private def boxE (b : Box) : Expr :=
  mkApp5 (mkConst ``Box.mk) (mkRawNatLit b.chart) (mkRawNatLit b.face)
    (mkRawNatLit b.K) (listIntE b.c) (listIntE b.h)

private def normalE (a : Normal) : Expr :=
  mkApp4 (mkConst ``Normal.mk) (mkRawNatLit a.top) (intE a.x) (intE a.y) (intE a.z)

private def treeE : Tree → Expr
  | .split d l r => mkApp3 (mkConst ``Tree.split) (mkRawNatLit d) (treeE l) (treeE r)
  | .dom c => mkApp (mkConst ``Tree.dom) (mkRawNatLit c)
  | .witness i j k a d => mkApp5 (mkConst ``Tree.witness) (mkRawNatLit i) (mkRawNatLit j)
      (mkRawNatLit k) (normalE a) (normalE d)

private def leaves : Tree → Nat
  | .split _ l r => leaves l + leaves r
  | _ => 1

private def declare (name : Name) (b proof : Expr) : CoreM Unit :=
  addDecl <| .thmDecl {
    name, levelParams := [], type := mkApp (mkConst ``Certified) b, value := proof }

private def join (b : Box) (d : Nat) (l r : Expr) : Expr :=
  mkApp4 (mkConst ``certified_split) (boxE b) (mkRawNatLit d) l r

/-- A separate declaration for each small tree releases the kernel's
reduction cache before the next check. Use literal boxes at each join
so that comparing the boxes only requires reducing one split. -/
private def proveTree (name : Name) (b : Box) (t : Tree) : CoreM Expr := do
  if let .split d l r := t then
    if leaves t > 16 then
      let (x, y) := b.split d
      return join b d (← proveTree (name.num 0) x l) (← proveTree (name.num 1) y r)
  let refl := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
  let box := boxE b
  declare name box (mkApp3 (mkConst ``certified_chunk) box (treeE t) refl)
  return mkConst name

private def pieceName (r i : Nat) := `Cayley.Kernel ++ Name.mkSimple s!"piece_{r}_{i}"

/-- Cyclic offsets chosen to balance the observed leaf counts across workers.
The proof of each root always uses all 16 pieces in geometric order. -/
private def pieceIndex (r worker : Nat) :=
  let offset := #[4, 6, 13, 9, 13, 8, 7, 14, 5, 6, 9, 7, 7, 1, 13][r]!
  (worker + offset) % 16

elab "cayley_batch " w:num : command => do
  let mut count := 0
  let mut largest := 0
  let mut ms := 0
  for r in [:15] do
    let i := pieceIndex r w.getNat
    let b := Search.pieceBox r i
    let t0 ← IO.monoMsNow
    let t ← match Search.search b with
      | .ok t => pure t
      | .error e => throwError "root {r}, piece {i}: {e}"
    ms := ms + ((← IO.monoMsNow) - t0)
    let n := leaves t
    largest := max largest n
    count := count + n
    let name := pieceName r i
    Command.liftCoreM do
      let proof ← proveTree (mkPrivateName (← getEnv) (name.str "chunk")) b t
      withExporting <| declare name (boxE b) proof
  logInfo m!"{count} leaves, largest piece {largest}, {ms} ms searching"

private def assemble (r i : Nat) (b : Box) : List Nat → Expr
  | [] => mkConst (pieceName r i)
  | d :: ds =>
    let (x, y) := b.split d
    join b d (assemble r (2*i) x ds) (assemble r (2*i+1) y ds)

elab "cayley_roots" : command => Command.liftCoreM do
  for r in [:15] do
    let name := `Cayley.Kernel ++ Name.mkSimple s!"root_{r}"
    withExporting <| declare name (mkApp (mkConst ``rootBox) (mkRawNatLit r))
      (assemble r 0 (rootBox r) (Search.pieceAxes r))

end

end Cayley.Kernel
