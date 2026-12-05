import TwoAxisHelicoid.PaperTwoFixedCoordinateEquatorsHaveActualSingularDoubleOrPlanarLeafContactsOnEverySphereOfEveryBlowdown
import TwoAxisHelicoid.NormalPlaneComplexCoordinates
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- Every equatorial circle of a physical plane is preconnected, using
a linear isometry from the complex plane onto the actual normal plane. -/
theorem a_physical_great_circle_is_preconnected {m:E3}(unit:‖m‖=1)(ρ:ℝ):
    IsPreconnected {z:E3|‖z‖=ρ ∧ inner ℝ z m=0}:=by
  let e:=normalReferencePlaneCoordinates unit
  let f:ℂ→E3:=fun z=>(e z:E3)
  have cf:Continuous f:=continuous_subtype_val.comp e.continuous
  have eq:f '' sphere (0:ℂ) ρ={z:E3|‖z‖=ρ ∧ inner ℝ z m=0}:=by
    ext q
    constructor
    · rintro ⟨w,ws,rfl⟩
      exact ⟨(e.norm_map w).trans (mem_sphere_zero_iff_norm.mp ws),(normalReferencePlane_mem _ _).mp (e w).property⟩
    · rintro ⟨normq,z⟩
      let p:normalReferencePlane m:=⟨q,(normalReferencePlane_mem _ _).mpr z⟩
      exact ⟨e.symm p,mem_sphere_zero_iff_norm.mpr ((e.symm.norm_map p).trans normq),
        congrArg Subtype.val (e.apply_symm_apply p)⟩
  rw [←eq]
  exact (isPreconnected_sphere (by norm_num [Complex.rank_real_complex]) (0:ℂ) ρ).image f cf.continuousOn

/-- A planar leaf through one point of a singularity-free great circle
contains the whole circle, regardless of singularities elsewhere on its
supporting plane. -/
theorem a_planar_leaf_meeting_a_regular_great_circle_contains_the_whole_circle
    (s:PaperSurface){a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {x m:E3}(reg:x∈L\S)(unit:‖m‖=1){ρ:ℝ}(size:‖x‖=ρ)
    (flat:∀y∈A.leaf x,inner ℝ y m=0)(free:∀y:E3,‖y‖=ρ→inner ℝ y m=0→y∉S):
    {y:E3|‖y‖=ρ ∧ inner ℝ y m=0}⊆A.leaf x:=by
  let C:={y:E3|‖y‖=ρ ∧ inner ℝ y m=0}
  let _ : PreconnectedSpace C:=isPreconnected_iff_preconnectedSpace.mp (a_physical_great_circle_is_preconnected unit ρ)
  let H:E3→L[ℝ]ℝ:={
    toFun:=fun v=>inner ℝ v m
    map_add':=fun a b=>inner_add_left _ _ _
    map_smul':=fun r v=>real_inner_smul_left _ _ _
    cont:=continuous_id.inner continuous_const }
  have z:=flat x (A.mem_leaf_self x)
  have orth:=A.leaf_tangent_of_constant_height reg H (d:=0) flat
  obtain ⟨W,wo,localPlane⟩:=A.leaf_open_in_plane_of_constant_normal reg unit orth
  let D:=(Subtype.val:C→E3) ⁻¹' A.leaf x
  have op:IsOpen D:=by
    have eq:D=(Subtype.val:C→E3) ⁻¹' W:=by
      ext p
      change p.val∈A.leaf x ↔ p.val∈W
      rw [localPlane]
      exact ⟨fun h=>h.1,fun h=>⟨h,p.property.2.trans z.symm⟩⟩
    rw [eq]
    exact wo.preimage continuous_subtype_val
  have cl:IsClosed D:=by
    have eq:D=(Subtype.val:C→E3) ⁻¹' closure (A.leaf x):=by
      ext p
      change p.val∈A.leaf x ↔ p.val∈closure (A.leaf x)
      exact ⟨fun h=>subset_closure h,fun h=>raw_single_flat_leaf_closed_away_from_singular finer A regular hits outside reg unit orth
        h (free p.val p.property.1 p.property.2) (p.property.2.trans z.symm)⟩
    rw [eq]
    exact isClosed_closure.preimage continuous_subtype_val
  have all:D=univ:=(show IsClopen D from ⟨cl,op⟩).eq_univ ⟨⟨x,size,z⟩,A.mem_leaf_self x⟩
  exact fun y hy=>show (⟨y,hy⟩:C)∈D from all.symm ▸ mem_univ _
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_physical_great_circle_is_preconnected
#print axioms TwoAxisHelicoid.Paper.a_planar_leaf_meeting_a_regular_great_circle_contains_the_whole_circle

