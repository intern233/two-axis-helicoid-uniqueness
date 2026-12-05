import TwoAxisHelicoid.PaperEveryPathInAnyPuncturedSecondarySingularPlaneHasActualUniformlyCloseOriginalLiftsFromAllSufficientlyLowMaterialSeedsRegardlessOfTheSideOfThePlane
import TwoAxisHelicoid.PaperApproximationAtEverySpatialToleranceOnAFilterFinerThanTheNaturalTailChoosesOneUniformlyConvergentFamilyOfActualMaterialRepresentatives
import TwoAxisHelicoid.PaperEveryCompactStarShapedProjectionWindowAvoidingTheUniquePunctureOfARealSecondarySingularHeightCarriesOneGenuineUniformlyShallowOriginalTransverseSection
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric InnerProductSpace
open scoped RealInnerProductSpace Topology ContDiff unitInterval
theorem each_punctured_secondary_singular_plane_has_actual_exact_fiber_seeds_at_every_point_and_every_planar_path_lifts_uniformly_from_every_such_original_seed_on_the_same_filter
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {w n:E3}(nz:w≠0)(wh:inner ℝ w n=0)(flat:IsFlatBlowdownPlane D.atlas n 0)
    {ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    (p:ℕ→s.carrier){t:ℕ→ℝ}(tp:∀i,0<t i)(tz:Tendsto t (D.l:Filter ℕ) (𝓝 0)):
    let o:=fun i=>a i • coordinateToEuclidean (s.position (p i))
    let b:=fun i=>a i/t i
    let Z:=fun i q=>coordinateToEuclidean (centeredCurvatureDilation s.position (p i) (b i) q)
    let S:=ActualSecondaryCurvatureConcentrations s a t o (D.l:Filter ℕ)
    let H:=fun y:E3=>inner ℝ n y
    let P:=concentrationPlaneProjection flat.1
    Tendsto o (D.l:Filter ℕ) (𝓝 w) → ∀z∈S,
    (∀y:E3,H y=H z → y≠z → ∃q:ℕ→s.carrier,Tendsto (fun i=>Z i (q i)) (D.l:Filter ℕ) (𝓝 y) ∧
      ∀ᶠ i in (D.l:Filter ℕ),P (Z i (q i))=P y ∧ q i∈OriginalProjectionChartRegion (P ∘ Z i)) ∧
    (∀γ:I→E3,Continuous γ → (∀u,H (γ u)=H z ∧ γ u≠z) → ∀q:ℕ→s.carrier,
      Tendsto (fun i=>Z i (q i)) (D.l:Filter ℕ) (𝓝 (γ 0)) → (∀ᶠ i in (D.l:Filter ℕ),P (Z i (q i))=P (γ 0)) →
      ∃f:ℕ→I→s.carrier,TendstoUniformly (fun i u=>Z i (f i u)) γ (D.l:Filter ℕ) ∧
        ∀ᶠ i in (D.l:Filter ℕ),Continuous (f i) ∧ f i 0=q i ∧ ∀u,P (Z i (f i u))=P (γ u) ∧ f i u∈OriginalProjectionChartRegion (P ∘ Z i)) := by
  classical
  intro o b Z S H P here z zs
  let _:Nonempty s.carrier:=⟨core⟩
  constructor
  · intro y yh yn
    have py:P z≠P y:=by
      intro eq
      exact yn (plane_projection_and_height_separate_points flat.1 eq.symm ((real_inner_comm n y).trans (yh.trans (real_inner_comm z n))))
    let W:Set ℂ:={P y}
    let ξ:W:=⟨P y,mem_singleton _⟩
    have star:=every_compact_star_shaped_piece_of_a_true_secondary_singular_level_avoiding_its_puncture_has_an_actual_transverse_material_section_with_arbitrarily_small_height D nz wh flat normal p tp tz here z zs W isCompact_singleton py y yh (mem_singleton _) (by
      intro u hu v
      have e:u=P y:=hu
      rw [e,sub_self,smul_zero,add_zero]
      exact mem_singleton _)
    let Good:=fun i (q:s.carrier)=>P (Z i q)=P y ∧ q∈OriginalProjectionChartRegion (P ∘ Z i)
    obtain ⟨q,pick,lim⟩:=one_same_filter_selection_of_admissible_material_representatives_converges_uniformly_when_every_fixed_tolerance_is_eventually_attainable (D.l:Filter ℕ) D.finer Good (fun i q (_:Unit)=>Z i q) (fun _=>y) (by
      intro ε ep
      filter_upwards [star ε ep] with i ⟨F,prop⟩
      obtain ⟨pr,near,reg⟩:=prop ξ
      refine ⟨F ξ,⟨pr,reg⟩,?_⟩
      intro _
      have bd:=the_distance_between_two_spatial_samples_is_at_most_their_orthogonal_projected_chord_plus_their_absolute_height_difference flat.1 (Z i (F ξ)) y
      change dist (Z i (F ξ)) y≤dist (P (Z i (F ξ))) (P y)+|H (Z i (F ξ))-H y| at bd
      change P (Z i (F ξ))=P y at pr
      rw [pr,dist_self,zero_add,yh] at bd
      exact bd.trans_lt near)
    exact ⟨q,lim.tendsto_at (),pick⟩
  · intro γ ct reg q cv ev
    let Good:=fun i (f:I→s.carrier)=>Continuous f ∧ f 0=q i ∧ ∀u,P (Z i (f u))=P (γ u) ∧ f u∈OriginalProjectionChartRegion (P ∘ Z i)
    have ch:Continuous (fun x:E3=>|H x-H z|):=((continuous_const.inner continuous_id).sub continuous_const).abs
    have val: |H (γ 0)-H z|=0:=by rw [(reg 0).1,sub_self,abs_zero]
    have hh:Tendsto (fun i=>|H (Z i (q i))-H z|) (D.l:Filter ℕ) (𝓝 0):=val ▸ ch.continuousAt.tendsto.comp cv
    obtain ⟨f,ok,lim⟩:=one_same_filter_selection_of_admissible_material_representatives_converges_uniformly_when_every_fixed_tolerance_is_eventually_attainable (D.l:Filter ℕ) D.finer Good (fun i f u=>Z i (f u)) γ (by
      intro ε ep
      obtain ⟨η,hp,path⟩:=every_true_original_seed_close_to_the_start_of_any_path_in_a_punctured_secondary_singular_plane_has_a_regular_original_lift_uniformly_close_to_that_entire_planar_path D nz wh flat normal p tp tz here z zs γ ct reg ε ep
      filter_upwards [path,ev,hh (Iio_mem_nhds hp)] with i act proj low
      obtain ⟨f,cf,start,law⟩:=act (q i) proj low
      exact ⟨f,⟨cf,start,fun u=>⟨(law u).1,(law u).2.2⟩⟩,fun u=>(law u).2.1⟩)
    exact ⟨f,lim,ok⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.each_punctured_secondary_singular_plane_has_actual_exact_fiber_seeds_at_every_point_and_every_planar_path_lifts_uniformly_from_every_such_original_seed_on_the_same_filter
