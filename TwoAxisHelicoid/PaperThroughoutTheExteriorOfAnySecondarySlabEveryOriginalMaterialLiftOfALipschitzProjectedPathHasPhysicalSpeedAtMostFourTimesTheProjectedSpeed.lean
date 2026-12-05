import TwoAxisHelicoid.PaperOnAnyCompactExteriorProjectionWindowAllOriginalSheetsOfAFixedHeightSlabHaveUniformlySmallHeightDerivativeOnEveryTrueUnitTangent
import TwoAxisHelicoid.PaperEveryContinuousTransverseMaterialTrackWhoseTruePlaneProjectionHasUniformSpeedHasPhysicalSpeedAtMostFourTimesItsProjectedSpeed
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology ContDiff unitInterval
theorem throughout_the_exterior_of_any_fixed_height_secondary_slab_all_original_material_lifts_have_physical_speed_at_most_four_times_the_projected_speed
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {w n:E3}(nz:w≠0)(wh:inner ℝ w n=0)(flat:IsFlatBlowdownPlane D.atlas n 0)
    {ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    (p:ℕ→s.carrier){t:ℕ→ℝ}(tp:∀i,0<t i)(tz:Tendsto t (D.l:Filter ℕ) (𝓝 0)):
    let o:=fun i=>a i • coordinateToEuclidean (s.position (p i))
    let b:=fun i=>a i/t i
    let Y:=fun i=>centeredCurvatureDilation s.position (p i) (b i)
    let Z:=fun i q=>coordinateToEuclidean (Y i q)
    let S:=ActualSecondaryCurvatureConcentrations s a t o (D.l:Filter ℕ)
    let H:=fun y:E3=>inner ℝ n y
    let P:=concentrationPlaneProjection flat.1
    Tendsto o (D.l:Filter ℕ) (𝓝 w) → ∃A>0,∀z∈S,∀W>0,∀γ:I→E3,Continuous γ →
      (∀u,H (γ u)=H z ∧ A*W<dist (P z) (P (γ u))) →
      ∀C:ℝ,(∀u v:I,dist (P (γ u)) (P (γ v))≤C*dist u v) →
      ∀ᶠ i in (D.l:Filter ℕ),∀f:I→s.carrier,Continuous f →
        (∀u,P (Z i (f u))=P (γ u) ∧ |H (Z i (f u))-H z|≤W) →
        ∀u v:I,dist (Z i (f u)) (Z i (f v))≤(4*C)*dist u v := by
  intro o b Y Z S H P here
  obtain ⟨A,Ap,tangents⟩:=over_all_compact_windows_of_the_exterior_of_a_fixed_height_slab_every_original_sheet_has_uniformly_small_axial_height_on_its_material_unit_tangents
    D nz wh flat normal p tp tz here (1/2) (by norm_num)
  refine ⟨A,Ap,?_⟩
  intro z zs W wp γ cγ far C speed
  obtain ⟨_,unit,_⟩:=original_geometric_normal_in_physical_chart s rfl normal
  filter_upwards [tangents z zs W wp (range γ) (isCompact_range cγ) (by rintro _ ⟨u,rfl⟩;exact far u)] with i trans
  intro f cf law
  let V:=fun q:s.carrier=>b i • coordinateToEuclidean (s.position q)
  have pos:0<b i:=div_pos (D.marks.positive i) (tp i)
  have eq(q:s.carrier):Z i q=V q-V (p i):=by
    dsimp only [Z,Y,centeredCurvatureDilation,V];rw [map_smul,map_sub,smul_sub]
  have distp(u v:I):dist (P (V (f u))) (P (V (f v)))=dist (P (γ u)) (P (γ v)):=by
    rw [←(law u).1,←(law v).1,eq,eq,map_sub,map_sub,dist_sub_right]
  have physical:=a_continuous_original_track_with_transverse_normals_and_controlled_projected_speed_has_physical_speed_bounded_by_four_times_that_projected_speed s normal pos flat.1 (⟨f,cf⟩:C(I,s.carrier)) (C:=C)
    (fun u v=>(distp u v).trans_le (speed u v)) (fun u=>
      if_all_unit_tangent_height_derivatives_are_less_than_one_half_the_true_unit_normal_has_axial_component_at_least_one_half
        flat.1 (unit _) (trans (γ u) (mem_range_self _) (f u) (law u).1 (law u).2))
  intro u v
  rw [eq,eq,dist_sub_right]
  exact physical u v
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.throughout_the_exterior_of_any_fixed_height_secondary_slab_all_original_material_lifts_have_physical_speed_at_most_four_times_the_projected_speed
