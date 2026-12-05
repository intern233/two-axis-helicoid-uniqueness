import TwoAxisHelicoid.PaperOneHighCurvatureMaterialMarkAwayFromTheCompactGenusCoreForcesQuantitativeTrueMaterialOnBothSidesOfEveryPlaneAtTheSameScale
import TwoAxisHelicoid.PaperEachFixedSecondarySpatialWindowAtANonzeroPrimaryLimitEventuallyClearsEveryFixedOriginalCoreWithExactDistanceScaling
import TwoAxisHelicoid.PaperEveryGenuineSecondarySingularPlaneGivesAUniformOneSidedCurvatureEstimateForAllOriginalSheetsInTheFullConeExteriorToItsUniquePuncture
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology ContDiff
theorem each_actual_secondary_singularity_has_a_universal_scale_proportional_original_material_height_excursion_on_each_requested_side
    : ∃d>0,∀(s:PaperSurface){l:Filter ℕ}{a t:ℕ→ℝ}{o:ℕ→E3}{w:E3},
    (∀i,0<a i) → (∀i,0<t i) → Tendsto a l (𝓝 0) → Tendsto t l (𝓝 0) →
    w≠0 → Tendsto o l (𝓝 w) → ∀{x:E3},x∈ActualSecondaryCurvatureConcentrations s a t o l →
    ∀n:E3,‖n‖=1 → ∀{R:ℝ},0<R →
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    let Z:=fun i (q:s.carrier)=>(t i)⁻¹ • (X i q-o i)
    ∀ᶠ i in l,∃q:s.carrier,Z i q∈ball x R ∧ d*R≤ inner ℝ (Z i q-x) n := by
  let d:=min 1 paper_unconditional_one_sided_disk_estimate.choose/256
  have dp:0<d:=div_pos (lt_min zero_lt_one paper_unconditional_one_sided_disk_estimate.choose_spec.1) (by norm_num)
  refine ⟨d,dp,?_⟩
  intro s l a t o w ap tp az tz nz ow x xs n un R rp X Z
  let r:=R/16
  have rpos:0<r:=div_pos rp (by norm_num)
  have eqR:16*r=R:=by dsimp only [r];ring
  let ζ:=min 1 paper_unconditional_one_sided_disk_estimate.choose
  let α:=ζ*r/8
  have zp:0<ζ:=lt_min zero_lt_one paper_unconditional_one_sided_disk_estimate.choose_spec.1
  have hp:0<α:=by dsimp only [α];positivity
  let c:=fun i=>o i+t i • x
  obtain ⟨scale,distScale,far⟩:=every_fixed_secondary_window_at_a_nonzero_primary_limit_has_exact_relative_scaling_and_eventually_clears_the_genus_core (coordinateToEuclidean ∘ s.position) tp az tz nz ow x
  change ∀i q,dist (X i q) (c i)=t i*dist (Z i q) x at distScale
  change ∀i q,X i q-c i=t i • (Z i q-x) at scale
  obtain ⟨B,_,cut⟩:=a_high_curvature_mark_in_a_core_free_physical_window_forces_a_quantitative_original_point_on_each_prescribed_side_at_the_same_scale s
  have same:d*R=α/2:=by dsimp only [d,α,ζ,r];ring
  rw [same]
  filter_upwards [far B (16*r),xs (α/4) (by positivity) (r⁻¹)] with i away ⟨p,near,high⟩
  have clear:a i*B+16*(t i*r)≤‖c i‖:=by
    change a i*B+t i*(16*r)≤‖c i‖ at away
    linarith only [away,show t i*(16*r)=16*(t i*r) by ring]
  have pNear:dist (X i p) (c i)<(ζ*(t i*r)/8)/4:=by
    change dist (Z i p) x<α/4 at near
    rw [distScale i p]
    have H:=mul_lt_mul_of_pos_left near (tp i)
    change t i*dist (Z i p) x<_
    dsimp only [α] at H
    linarith only [H,show t i*(ζ*r/8/4)=ζ*(t i*r)/8/4 by ring]
  have pHigh:(t i*r)⁻¹<surfaceCurvatureScale (fun q=>a i • s.position q) p:=by
    change r⁻¹<t i*surfaceCurvatureScale (fun q=>a i • s.position q) p at high
    have H: r⁻¹/t i<surfaceCurvatureScale (fun q=>a i • s.position q) p:=(div_lt_iff₀ (tp i)).mpr (by rwa [mul_comm])
    convert H using 1; field_simp [(tp i).ne',rpos.ne']
  obtain ⟨q,qNear,qSide⟩:=cut (a i) (ap i) (c i) n un (t i*r) (mul_pos (tp i) rpos) clear ⟨p,pNear,pHigh⟩
  refine ⟨q,mem_ball.mpr ?_,?_⟩
  · apply (mul_lt_mul_iff_right₀ (tp i)).mp
    change dist (X i q) (c i)<16*(t i*r) at qNear
    rw [distScale i q] at qNear
    change t i*dist (Z i q) x<_
    rw [←eqR]
    linarith only [qNear,show 16*(t i*r)=t i*(16*r) by ring]
  · apply (mul_le_mul_iff_right₀ (tp i)).mp
    change ζ*(t i*r)/8/2 ≤ inner ℝ (X i q-c i) n at qSide
    rw [scale i q,real_inner_smul_left] at qSide
    change t i*(α/2)≤t i*inner ℝ (Z i q-x) n
    dsimp only [α]
    linarith only [qSide,show t i*(ζ*r/8/2)=ζ*(t i*r)/8/2 by ring]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.each_actual_secondary_singularity_has_a_universal_scale_proportional_original_material_height_excursion_on_each_requested_side
