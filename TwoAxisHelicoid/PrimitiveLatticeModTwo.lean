import TwoAxisHelicoid.ReflectionAxisPrimitivePeriod

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set

/-- The actual primitive period is nonzero modulo twice the actual lattice.
This is a fact about the existing lattice, not a replacement definition
of a singular homology class. -/
theorem primitive_lattice_vector_not_twice (L : PeriodPair) (ω : ℂ)
    (primitive : ∀ k : ℤ, ∀ ν∈L.lattice, ω=(k : ℝ) • ν → k=1 ∨ k= -1) :
    ∀ ν∈L.lattice, ω≠(2 : ℝ) • ν := by
  intro ν member equal
  have impossible := primitive 2 ν member (by simpa using equal)
  norm_num at impossible

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.primitive_lattice_vector_not_twice
