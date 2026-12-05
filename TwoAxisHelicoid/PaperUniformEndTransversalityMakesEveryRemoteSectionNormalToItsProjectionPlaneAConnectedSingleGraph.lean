import TwoAxisHelicoid.PaperSmoothProjectedExteriorChart
import Mathlib.Topology.Connected.Clopen
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Function Filter Metric Topology Matrix
open scoped Topology Matrix Manifold ContDiff RealInnerProductSpace

/-- Under a proper projection that has one inverse chart above an exterior
disk, preimages of arbitrary connected sets in that exterior are connected. -/
theorem a_proper_projection_with_one_exterior_chart_has_preconnected_preimages
    {M:Type*} [TopologicalSpace M] (G:M→ℂ) (proper:IsProperMap G)
    {r:ℝ} (e:OpenPartialHomeomorph ℂ M) (target:e.target={p:M | r<‖G p‖})
    (source:e.source=G '' {p:M | r<‖G p‖}) (inv:(e.symm:M→ℂ)=G)
    {A:Set ℂ} (conn:IsPreconnected A) (ext:∀z∈A, r<‖z‖): IsPreconnected (G ⁻¹' A) := by
  by_cases meet : (G ⁻¹' A).Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp meet]
    exact isPreconnected_empty
  obtain ⟨q,hq⟩ := meet
  let K := (Subtype.val:A→ℂ) ⁻¹' range G
  have same : K=(Subtype.val:A→ℂ) ⁻¹' e.source := by
    ext a
    change a.val∈range G ↔ a.val∈e.source
    rw [source]
    exact ⟨fun ⟨p,eq⟩=>⟨p,by change r<‖G p‖;rw [eq];exact ext a a.property,eq⟩,fun ⟨p,_,eq⟩=>⟨p,eq⟩⟩
  have cl : IsClopen K :=
    ⟨proper.isClosedMap.isClosed_range.preimage continuous_subtype_val,same ▸ e.open_source.preimage continuous_subtype_val⟩
  let _ : PreconnectedSpace A:=isPreconnected_iff_preconnectedSpace.mp conn
  have all := isPreconnected_univ.subset_isClopen cl (show ((univ:Set A)∩K).Nonempty from
    ⟨⟨G q,hq⟩,mem_univ _,q,rfl⟩)
  have ins : A⊆e.source := fun z h=>show (⟨z,h⟩:A)∈(Subtype.val:A→ℂ) ⁻¹' e.source from same ▸ all (mem_univ _)
  have eq : G ⁻¹' A=e '' A := by
    ext p
    constructor
    · intro h
      refine ⟨G p,h,?_⟩
      rw [←inv]
      exact e.symm.left_inv (by change p∈e.target;rw [target];exact ext (G p) h)
    · rintro ⟨z,h,rfl⟩
      change G (e z)∈A
      rw [←inv,e.left_inv (ins h)]
      exact h
  rw [eq]
  exact conn.image _ (e.continuousOn.mono ins)

theorem projected_physical_inner_height {n:E3} (un:‖n‖=1) (v:E3) (a:ℂ) :
    inner ℝ v (concentrationPlaneInclusion un a)=inner ℝ (concentrationPlaneProjection un v) a := by
  let I:=normalReferencePlaneCoordinates un
  change inner ℝ v ((I a):E3)=inner ℝ (I.symm ((normalReferencePlane n).orthogonalProjectionOnto v)) a
  rw [←I.inner_map_map,I.apply_symm_apply,Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]

/-- All actual sufficiently high plane sections normal to a unit in-plane
direction are preconnected if the end normals are uniformly transverse. -/
theorem uniform_original_transversality_gives_preconnected_remote_sections_in_all_in_plane_directions
    (s:PaperSurface) {N:E3→E3} (normal:IsGeometricUnitNormalField s.image N)
    {n:E3} (un:‖n‖=1) {R δ:ℝ} (dp:0<δ)
    (angle:∀p:s.carrier,R<‖coordinateToEuclidean (s.position p)‖→δ≤|inner ℝ n (N (coordinateToEuclidean (s.position p)))|):
    ∀ v:ℂ, ‖v‖=1 → ∀ c:ℝ, max R 0 < |c| →
      IsPreconnected {p:s.carrier | inner ℝ (coordinateToEuclidean (s.position p)) (concentrationPlaneInclusion un v)=c} := by
  intro v unit c high
  let X:=coordinateToEuclidean ∘ s.position
  let G:=concentrationPlaneProjection un ∘ X
  obtain ⟨proper,_,_⟩:=original_uniformly_transverse_projection_is_proper s normal un dp angle
  obtain ⟨e,tgt,src,inv⟩:=original_transverse_exterior_has_single_smooth_chart s normal un dp angle
  let A: Set ℂ := {z | inner ℝ z v=c}
  have conn : IsPreconnected A := by
    let f := innerSL ℝ v
    have eq : A=f ⁻¹' {c} := by ext z;exact (show inner ℝ z v=c ↔ inner ℝ v z=c from by rw [real_inner_comm])
    rw [eq]
    exact ((convex_singleton c).linear_preimage f.toLinearMap).isPreconnected
  have ext : ∀ z∈A, max R 0<‖z‖ := by
    intro z hz
    change inner ℝ z v=c at hz
    exact high.trans_le (by rw [←hz];simpa only [unit,mul_one] using abs_real_inner_le_norm z v)
  have eq : {p:s.carrier | inner ℝ (coordinateToEuclidean (s.position p)) (concentrationPlaneInclusion un v)=c}=G ⁻¹' A := by
    ext p
    change inner ℝ (X p) (concentrationPlaneInclusion un v)=c ↔ inner ℝ (G p) v=c
    rw [projected_physical_inner_height]
    rfl
  rw [eq]
  exact a_proper_projection_with_one_exterior_chart_has_preconnected_preimages G proper e.toOpenPartialHomeomorph tgt src inv conn ext
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_proper_projection_with_one_exterior_chart_has_preconnected_preimages
#print axioms TwoAxisHelicoid.Paper.uniform_original_transversality_gives_preconnected_remote_sections_in_all_in_plane_directions
