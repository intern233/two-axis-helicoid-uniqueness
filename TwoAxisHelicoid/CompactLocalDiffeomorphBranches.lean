import TwoAxisHelicoid.Vendor.Plateau.Topology.Manifold.PartialDiffeomorph
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Compactness.Compact

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [T2Space M] [T2Space N] [ChartedSpace ℂ M] [ChartedSpace ℂ N]

omit [T2Space M] [ChartedSpace ℂ M] [ChartedSpace ℂ N] in
theorem compact_local_homeomorph_fiber_finite {F : M → N}
    (localF : IsLocalHomeomorph F) {K : Set M} (compact : IsCompact K) (y : N) :
    (K ∩ F ⁻¹' {y}).Finite := by
  have image : F '' (K ∩ F ⁻¹' {y}) ⊆ {y} := by
    rintro z ⟨x,hx,rfl⟩
    exact hx.2
  exact (compact.inter_right (isClosed_singleton.preimage localF.continuous)).finite
    (localF.isLocalHomeomorphOn.isDiscrete_of_image ((finite_singleton y).subset image).isDiscrete)

/-- Near every target point, a local diffeomorphism has finitely many
pairwise disjoint smooth inverse branches accounting for every point
of a prescribed compact subset. No properness or global injectivity of
the local diffeomorphism is assumed. -/
theorem compact_local_diffeomorph_inverse_branches {F : M → N}
    (localF : IsLocalDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F)
    {K : Set M} (compact : IsCompact K) (y : N) :
    ∃ (s : Finset M) (Φ : M → PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) M N ∞) (V : Set N),
      IsOpen V ∧ y∈V ∧
      (∀ i∈s,V ⊆ (Φ i).target) ∧
      (∀ i,EqOn F (Φ i) (Φ i).source) ∧
      (s : Set M).PairwiseDisjoint (fun i => (Φ i).source) ∧
      ∀ x∈K,F x∈V → ∃ i∈s,x∈(Φ i).source := by
  classical
  have finite := compact_local_homeomorph_fiber_finite localF.isLocalHomeomorph compact y
  let s := finite.toFinset
  obtain ⟨O,openO,disjointO⟩ := finite.t2_separation
  have continuousF : Continuous F := localF.isLocalHomeomorph.continuous
  choose Ψ center same using localF
  let Φ (x : M) := DifferentialGeometry.Topology.PartialDiffeomorph.restrict
    (Ψ x) (O x) (openO x).2
  have centerΦ (x : M) : x∈(Φ x).source := ⟨center x,(openO x).1⟩
  have sameΦ (i : M) : EqOn F (Φ i) (Φ i).source := fun _ hx => same i hx.1
  let U := ⋃ i∈s,(Φ i).source
  have openU : IsOpen U := isOpen_iUnion fun i => isOpen_iUnion fun _ => (Φ i).open_source
  let W := ⋂ i∈s,(Φ i).target
  have openW : IsOpen W := s.finite_toSet.isOpen_biInter fun i _ => (Φ i).open_target
  have pointW : y∈W := by
    apply mem_iInter.mpr
    intro i
    apply mem_iInter.mpr
    intro hi
    have value : F i=y := (finite.mem_toFinset.mp hi).2
    have target := (Φ i).map_source (centerΦ i)
    rw [←sameΦ i (centerΦ i),value] at target
    exact target
  have closedBad : IsClosed (F '' (K \ U)) :=
    ((compact.diff openU).image continuousF).isClosed
  have pointGood : y∉F '' (K \ U) := by
    rintro ⟨x,⟨hx,off⟩,value⟩
    have index : x∈s := finite.mem_toFinset.mpr ⟨hx,value⟩
    exact off (mem_iUnion.mpr ⟨x,mem_iUnion.mpr ⟨index,centerΦ x⟩⟩)
  let V := (F '' (K \ U))ᶜ ∩ W
  refine ⟨s,Φ,V,closedBad.isOpen_compl.inter openW,⟨pointGood,pointW⟩,?_,sameΦ,?_,?_⟩
  · intro i hi z hz
    exact mem_iInter.mp (mem_iInter.mp hz.2 i) hi
  · intro i hi j hj different
    exact (disjointO (finite.mem_toFinset.mp hi) (finite.mem_toFinset.mp hj) different).mono
      inter_subset_right inter_subset_right
  · intro x hx hFx
    have inside : x∈U := by
      by_contra off
      exact hFx.1 ⟨x,⟨hx,off⟩,rfl⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp inside
    obtain ⟨index,member⟩ := mem_iUnion.mp hi
    exact ⟨i,index,member⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.compact_local_homeomorph_fiber_finite
#print axioms TwoAxisHelicoid.compact_local_diffeomorph_inverse_branches
