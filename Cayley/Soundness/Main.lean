module

public import Cayley.Soundness.Leaf.Domain
public import Cayley.Soundness.Leaf.Gap

@[expose] public section

namespace Cayley

open Noperthedron Projective

/-- Certificates for the 12 root boxes refute Rupertness. -/
theorem kernel_sound (h : ∀ i < 12, Checker.Certified (Checker.rootBox i)) : ¬ IsRupert exactVerts :=
  sufficient domain_sound (gap_of_support support_sound) (fun i => h i i.isLt)

end Cayley

end
