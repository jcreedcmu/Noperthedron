module

public import CayleyKernel.Main

/-!
# Proved solution

The theorems of `Challenge.lean`, proved by the kernel-checked proof in `CayleyKernel.Main`.
-/

/-- The Noperthedron does not have the Rupert property. -/
public theorem noperthedron_not_rupert : ¬ IsRupert Noperthedron.exactVerts :=
  Cayley.Kernel.noperthedron_not_rupert

/-- There exists a convex polyhedron with nonempty interior that does not have the
Rupert property. -/
public theorem exists_not_rupert : ExistsNonRupertPolyhedron :=
  Cayley.Kernel.exists_not_rupert
