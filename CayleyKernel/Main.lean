module

public import CayleyKernel.All
public import Cayley.Soundness.Main
public import Noperthedron.MainTheorem
public import Noperthedron.Vertices.InteriorNonempty

@[expose] public section

/-!
# The Noperthedron is not Rupert (kernel-checked, projective view and Cayley coordinates)

The elaborator finds the trees in memory. The kernel checks each small subtree by
reflexivity, and `Cayley.kernel_sound` turns the per-root facts into the theorem.
-/

namespace Cayley.Kernel

open Cayley.Checker Noperthedron

theorem noperthedron_not_rupert : ¬ IsRupert exactVerts := by
  apply kernel_sound
  intro i hi
  interval_cases i
  · exact root_0
  · exact root_1
  · exact root_2
  · exact root_3
  · exact root_4
  · exact root_5
  · exact root_6
  · exact root_7
  · exact root_8
  · exact root_9
  · exact root_10
  · exact root_11
  · exact root_12
  · exact root_13
  · exact root_14

/-- There exists a convex polyhedron that does not have the Rupert property. -/
theorem exists_not_rupert : ExistsNonRupertPolyhedron :=
  ⟨exactVerts, interior_exactVerts_hull_nonempty, noperthedron_not_rupert⟩

end Cayley.Kernel

end

#print axioms Cayley.Kernel.exists_not_rupert
