import TwoAxisHelicoid.PaperAnArbitraryContinuousInjectiveMaterialPlaneCoordinateIsAnOpenEmbedding
import TwoAxisHelicoid.PaperTheOpenMaterialHalfStripIsAPlaneAndCarriesTheSameFiniteNodalComponents
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Function
open scoped Topology unitInterval

/-- A continuous, injective material coordinate on the open interior
of a polar strip has an open complex image; the original strip
component count transfers verbatim to this plane parametrization. -/
theorem each_polar_strip_has_a_plane_parametrization_transporting_its_actual_nodal_counts_and_all_continuous_injective_complex_coordinates
    (B:ℝ):
    ∃φ:Schoenflies.Plane→unitInterval×Ici B,IsEmbedding φ ∧ range φ=openMaterialPolarStrip B ∧
      (∀O:Set (unitInterval×Ici B),
        (connectedComponentIn (O∩openMaterialPolarStrip B) '' (O∩openMaterialPolarStrip B)).Finite→
        (connectedComponentIn (φ ⁻¹' O) '' (φ ⁻¹' O)).Finite) ∧
      ∀g:unitInterval×Ici B→ℂ,ContinuousOn g (openMaterialPolarStrip B)→InjOn g (openMaterialPolarStrip B)→IsOpenEmbedding (g ∘ φ):=by
  obtain ⟨e⟩:=the_open_material_polar_parameter_strip_is_homeomorphic_to_the_whole_plane B
  let W:=openMaterialPolarStrip B
  let φ:=fun p:Schoenflies.Plane=>(e p).val
  have pe:IsEmbedding φ:=IsEmbedding.subtypeVal.comp e.isEmbedding
  have pin(p:Schoenflies.Plane):φ p∈W:=(e p).property
  have pr:range φ=W:=by
    ext z
    constructor
    · rintro ⟨p,rfl⟩;exact pin p
    · intro hz
      exact ⟨e.symm ⟨z,hz⟩,congrArg Subtype.val (e.apply_symm_apply ⟨z,hz⟩)⟩
  refine ⟨φ,pe,pr,?_,?_⟩
  · intro O finite
    have law:φ ⁻¹' (O∩W)=φ ⁻¹' O:=by ext z;exact ⟨And.left,fun oz=>⟨oz,pin z⟩⟩
    rw [←law]
    exact finitely_many_ambient_components_in_the_range_of_an_embedding_remain_finite_in_its_parameters φ pe (O∩W) (pr ▸ inter_subset_right) finite
  · intro g cg gi
    let k:=g ∘ φ
    have ck:Continuous k:=cg.comp_continuous pe.continuous pin
    have ki:Injective k:=fun x y eq=>pe.injective (gi (pin x) (pin y) eq)
    let c:=Complex.orthonormalBasisOneI.repr.toHomeomorph
    have be:=a_continuous_injection_of_the_complex_plane_is_an_open_embedding (k ∘ c) (ck.comp c.continuous) (ki.comp c.injective)
    have bb:=be.comp c.symm.isOpenEmbedding
    have eq:(k ∘ c) ∘ c.symm=k:=funext fun p=>congrArg k (c.apply_symm_apply p)
    rw [eq] at bb
    exact bb
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.each_polar_strip_has_a_plane_parametrization_transporting_its_actual_nodal_counts_and_all_continuous_injective_complex_coordinates
