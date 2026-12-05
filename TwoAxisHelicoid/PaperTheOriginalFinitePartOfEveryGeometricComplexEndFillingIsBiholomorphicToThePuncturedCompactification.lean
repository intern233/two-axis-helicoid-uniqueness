import TwoAxisHelicoid.ComplexEndCompactification
import Mathlib.Geometry.Manifold.LocalDiffeomorph
set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Filter Complex Topology Function
open scoped Topology Manifold ContDiff OnePoint

/-- In a filling obtained from the original puncture chart, the canonical
finite-part inclusion identifies the original Riemann surface
biholomorphically with the entire complement of the added point. -/
theorem the_canonical_inclusion_of_a_geometrically_filled_end_is_a_biholomorphism_onto_the_finite_part
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ,ℂ) ω M]
    (E : PuncturedComplexEnd M) (hol : E.coord ∈ IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M) :
    letI := compactifiedEndAtlas E
    IsLocalDiffeomorph 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some : M → OnePoint M) ∧
      InjOn (OnePoint.some : M → OnePoint M) univ ∧
      range (OnePoint.some : M → OnePoint M) = {OnePoint.infty}ᶜ := by
  let _ := compactifiedEndAtlas E
  let _ := compactifiedEndAtlas_isManifold E hol
  have ran : range (OnePoint.some : M → OnePoint M) = {OnePoint.infty}ᶜ := by
    ext q
    cases q using OnePoint.rec with
    | infty => simp
    | coe x => simp
  refine ⟨?_,OnePoint.coe_injective.injOn,ran⟩
  intro p
  let inverse := fun z : OnePoint M => z.elim p id
  have smooth : ContMDiffOn 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω inverse (range (OnePoint.some : M → OnePoint M)) := by
    rintro _ ⟨q,rfl⟩
    let e := chartAt ℂ q
    let f := finiteOnePointChart e
    have hem := IsManifold.subset_maximalAtlas (I:=𝓘(ℂ,ℂ)) (n:=ω) (chart_mem_atlas ℂ q)
    have fm : f ∈ IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω (OnePoint M) :=
      IsManifold.subset_maximalAtlas (show f ∈ atlas ℂ (OnePoint M) from Or.inl ⟨e,chart_mem_atlas ℂ q,rfl⟩)
    have eqin : q ∈ e.source := mem_chart_source ℂ q
    have fin : (q:OnePoint M) ∈ f.source := (finiteOnePointChart_coe_source _ _).mpr eqin
    have inv := (contMDiffAt_symm_of_mem_maximalAtlas hem (e.map_source eqin)).comp (q:OnePoint M)
      (contMDiffAt_of_mem_maximalAtlas fm fin)
    apply ContMDiffAt.contMDiffWithinAt
    apply inv.congr_of_eventuallyEq
    filter_upwards [f.open_source.mem_nhds fin] with y hy
    obtain ⟨w,hw,rfl⟩ := hy
    exact (e.left_inv hw).symm
  let d : PartialDiffeomorph 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) M (OnePoint M) ω := {
    toPartialEquiv := {
      toFun := OnePoint.some
      invFun := inverse
      source := univ
      target := range OnePoint.some
      map_source' := fun q _ => ⟨q,rfl⟩
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun _ _ => rfl
      right_inv' := by rintro _ ⟨q,rfl⟩; rfl }
    open_source := isOpen_univ
    open_target := OnePoint.isOpenEmbedding_coe.isOpen_range
    contMDiffOn_toFun := (compactifiedEnd_inclusion_contMDiff E).contMDiffOn
    contMDiffOn_invFun := smooth }
  exact ⟨d,mem_univ _,fun _ _ => rfl⟩

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.the_canonical_inclusion_of_a_geometrically_filled_end_is_a_biholomorphism_onto_the_finite_part
