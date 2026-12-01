import TwoAxisHelicoid.LocalDiffeomorphFiberSum
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.Algebra.Structures

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff BigOperators

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace ℂ M] [ChartedSpace ℂ N] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- A finite subordinate smooth partition also decomposes continuous
compactly supported functions into continuous branch pieces. -/
theorem local_diffeomorph_continuous_compact_decomposition {F : M → N}
    (localF : IsLocalDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F)
    {u : M → ℝ} (smooth : Continuous u)
    (compact : HasCompactSupport u) :
    ∃ (s : Finset M) (Φ : s → PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) M N ∞) (v : s → M → ℝ),
      (∀ i,EqOn F (Φ i) (Φ i).source) ∧
      (∀ i,Continuous (v i) ∧ HasCompactSupport (v i) ∧
        tsupport (v i)⊆(Φ i).source) ∧
      ∀ x,∑ i,v i x=u x := by
  classical
  choose Ψ center same using localF
  obtain ⟨s,covered⟩ := compact.elim_finite_subcover
    (fun x => (Ψ x).source) (fun x => (Ψ x).open_source)
    (fun x _ => mem_iUnion.mpr ⟨x,center x⟩)
  have cover : tsupport u ⊆ ⋃ i : s,(Ψ (i:M)).source := by
    intro x hx
    obtain ⟨i,hi,member⟩ := mem_iUnion₂.mp (covered hx)
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,member⟩
  obtain ⟨ρ,subordinate⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ,ℂ)
    compact.isClosed (fun i : s => (Ψ (i:M)).source) (fun i => (Ψ (i:M)).open_source) cover
  let v (i : s) : M → ℝ := fun x => ρ i x*u x
  refine ⟨s,fun i => Ψ i,v,fun i => same i,?_,?_⟩
  · intro i
    exact ⟨(ρ i).contMDiff.continuous.mul smooth,compact.mul_left,
      (tsupport_mul_subset_left (f := (ρ i : M → ℝ)) (g := u)).trans (subordinate i)⟩
  · intro x
    change (∑ i,ρ i x*u x)=u x
    rw [←Finset.sum_mul]
    by_cases inside : x∈tsupport u
    · have unity : ∑ i,ρ i x=1 := by
        simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one inside
      rw [unity,one_mul]
    · have zero : u x=0 := notMem_support.mp (fun nonzero => inside (subset_tsupport u nonzero))
      rw [zero,mul_zero]

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.local_diffeomorph_continuous_compact_decomposition
