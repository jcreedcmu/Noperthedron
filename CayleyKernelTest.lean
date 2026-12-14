module

import all CayleyKernel.Prove
meta import all CayleyKernel.Prove

/-! CI checks one small root end to end. The normal build proves the full
theorem in CayleyKernel.Main without importing this test. -/

open Lean Elab Cayley Cayley.Checker Cayley.Kernel

set_option Elab.async false
set_option maxHeartbeats 0

run_cmd Command.liftCoreM do
  let b := rootBox 11
  let t ← IO.ofExcept (Search.search b)
  let proof ← proveTree (mkPrivateName (← getEnv) `chunk) b t
  declare `sampleRoot (mkApp (mkConst ``rootBox) (mkRawNatLit 11)) proof

example : Certified (rootBox 11) := sampleRoot
#print axioms sampleRoot
