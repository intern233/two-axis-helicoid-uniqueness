import TwoAxisHelicoid.PaperTheHeightDeficitOfASpecifiedOneSidedActualMacroscopicSpiralBelowATrueInclinedPhysicalPlaneObeysAFourthRootRadialGrowthEstimateAlongEveryInteriorRayOfOneFixedWideSector
import TwoAxisHelicoid.PaperEveryPointOfAnActualFixedTurnSmallSlopeOriginalMacroscopicBlowupGraphHasAShortTruePhysicalPathFromItsOwnCurvatureCoreWithOneBudgetIndependentOfItsInnerCurvatureRadiusAndDilation
import TwoAxisHelicoid.PaperAnOriginalAnchoredMultigraphAtEveryRadiusAboveItsCoreHasTrueSpatialDistanceFromItsOwnCenterAtMostThatRadiusPlusItsAnchoredSmallSlopeHeightBudget
import TwoAxisHelicoid.PaperTheFixedWidthLogarithmicDisksAboutAWideCentralRadialSegmentOfAnActualPolarMultigraphAllLieInsideTheOriginalOpenSheetDomain
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex Matrix InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace Manifold
theorem a_one_sided_true_physical_path_window_of_fixed_budget_around_an_aligned_macroscopic_spiral_core_forces_all_its_central_rays_at_each_fixed_interior_radius_into_an_arbitrarily_thin_band_below_the_physical_ceiling :
    ∃W>0,∀(N:ℕ){σ L R:ℝ},0≤σ→σ^2≤1/4→0<R→Real.log R+W<Real.log L→0<L→∀η>0,∃δ>0,
    ∀(s:PaperSurface){a:ℝ},0<a→∀(p:s.carrier){ℓ b:ℝ},0<ℓ→ℓ<δ→
    let X:=fun v:s.carrier=>a • coordinateToEuclidean (s.position v)
    ∀G:OriginalAnchoredBlowupGraph X (fun v=>a • s.position v) p ℓ L N σ b,
    ∀{n:E3},‖n‖=1→‖graphFrameHorizontal G.T n‖≤1/4→∀c:ℝ,|inner ℝ (X p) n-c|<δ →
    (∀v:s.carrier,HasShortPhysicalPath X p v (2*((4*Real.pi*(N:ℝ)+2*Real.exp 1+4)*L+1)) → inner ℝ (X v) n<c) →
    ∀θ∈Ioo (G.α+W) (G.α+2*Real.pi*(N:ℝ)-W),
      |inner ℝ (X (G.Ψ ⟨Real.log R,θ⟩)) n-c|<η:=by
  obtain ⟨W,wp,comparison⟩:=the_signed_physical_height_deficit_of_an_actual_one_sided_anchored_multigraph_below_a_true_plane_obeys_a_fourth_root_radial_growth_bound_on_every_ray_in_one_universal_fixed_width_sector
  refine ⟨W,wp,?_⟩
  intro N σ L R sn small Rp outer Lp η ep
  let C:=minimalGraphSeparationHarnackConstant^2
  let A:=6+σ*(2*Real.pi*(N:ℝ)+1)
  have cn:0≤C:=sq_nonneg _
  have an:0<A:=by dsimp only [A];positivity
  have rz:Tendsto (fun r:ℝ=>(C*A)*Real.sqrt (R*r)) (𝓝 0) (𝓝 0):=by
    simpa only [id_eq,mul_zero,Real.sqrt_zero] using (((tendsto_id : Tendsto (fun x:ℝ=>x) (𝓝 0) (𝓝 0)).const_mul R).sqrt.const_mul (C*A))
  have good:∀ᶠ r in 𝓝 (0:ℝ),(C*A)*Real.sqrt (R*r)<η:=rz.eventually_lt_const ep
  obtain ⟨g,gp,room⟩:=Metric.mem_nhds_iff.mp good
  let r:=min (g/2) (R/2)
  have rp:0<r:=lt_min (half_pos gp) (half_pos Rp)
  have rR:r<R:=(min_le_right _ _).trans_lt (half_lt_self Rp)
  have rg:r<g:=(min_le_left _ _).trans_lt (half_lt_self gp)
  have test:(C*A)*Real.sqrt (R*r)<η:=room (show r∈ball (0:ℝ) g from mem_ball_zero_iff.mpr (by simpa only [Real.norm_eq_abs,abs_of_pos rp] using rg))
  let δ:=min (r/2) (r/Real.exp W)
  have dp:0<δ:=lt_min (half_pos rp) (div_pos rp (Real.exp_pos _))
  refine ⟨δ,dp,?_⟩
  intro s a ap p ℓ b lp ld X G n unit tilt c mark cap θ ang
  have lr:ℓ<r:=ld.trans ((min_le_left _ _).trans_lt (half_lt_self rp))
  have RL:R<L:=by apply (Real.log_lt_log_iff Rp Lp).mp;linarith only [outer,wp]
  have lL:=lr.trans (rR.trans RL)
  have guard:Real.log (ℓ/4)+W<Real.log r:=by
    apply Real.exp_lt_exp.mp
    rw [Real.exp_add,Real.exp_log (div_pos lp (by norm_num)),Real.exp_log rp]
    have sz:= (lt_div_iff₀ (Real.exp_pos W)).mp (ld.trans_le (min_le_right _ _))
    nlinarith only [sz,mul_pos lp (Real.exp_pos W)]
  let U:=almostFlatLogRegion (ℓ/4) L G.α N
  let x:ℂ:=⟨Real.log r,θ⟩
  let z:ℂ:=⟨Real.log R,θ⟩
  have tube:= the_closed_logarithmic_disks_about_an_entire_radial_segment_in_a_wide_central_sector_are_all_contained_in_the_actual_open_multigraph_domain rp rR.le guard outer ang.1 (by linarith only [ang.2])
  have xU:x∈U:=tube x (left_mem_segment ℝ x z) (mem_closedBall_self wp.le)
  have zU:z∈U:=tube z (right_mem_segment ℝ x z) (mem_closedBall_self wp.le)
  have paths:=all_material_points_of_a_genuine_anchored_original_small_slope_multigraph_are_reached_from_its_own_core_with_one_true_physical_path_budget_independent_of_its_inner_radius_and_physical_dilation s ap lp lL small G
  have positive(w:ℂ)(hw:w∈U):0<c-inner ℝ (X (G.Ψ w)) n:=sub_pos.mpr (cap _ (paths w hw))
  have cmp:=comparison G unit tilt small c positive (z:=z) (w:=x) tube
  have size:=the_actual_spatial_distance_of_each_anchored_multigraph_mark_from_its_own_core_is_at_most_its_physical_radius_plus_the_sharp_anchored_height_bound lp lL sn G x xU (Real.log_le_log lp lr.le)
  change dist (X (G.Ψ x)) (X p) ≤ Real.exp (Real.log r)+3*ℓ+σ*(2*Real.pi*(N:ℝ)*ℓ+Real.exp (Real.log r)) at size
  rw [Real.exp_log rp] at size
  have vert:=abs_real_inner_le_norm (X (G.Ψ x)-X p) n
  rw [inner_sub_left,unit,mul_one,←dist_eq_norm] at vert
  have base:c-inner ℝ (X (G.Ψ x)) n≤A*r:=by
    have m:|inner ℝ (X p) n-c|<r:=mark.trans ((min_le_left _ _).trans_lt (half_lt_self rp))
    dsimp only [A]
    nlinarith only [(abs_lt.mp m).1,(abs_le.mp vert).1,size,lr,mul_nonneg sn (mul_nonneg (show 0≤2*Real.pi*(N:ℝ) by positivity) (sub_nonneg.mpr lr.le)),rp]
  have norm:‖x-z‖=Real.log R-Real.log r:=by
    have eq:x-z=((Real.log r-Real.log R:ℝ):ℂ):=by apply Complex.ext <;> simp [x,z]
    rw [eq,Complex.norm_real,Real.norm_eq_abs,abs_of_neg (sub_neg.mpr (Real.log_lt_log rp rR)),neg_sub]
  let D:=Real.log R-Real.log r
  have dn:0≤D:=sub_nonneg.mpr (Real.log_le_log rp rR.le)
  have fact:Real.exp (D/2)*r=Real.sqrt (R*r):=by
    have sq:(Real.exp (D/2)*r)^2=R*r:=by
      rw [mul_pow,←Real.exp_nat_mul];push_cast;rw [show (2:ℝ)*(D/2)=D by ring]
      dsimp only [D];rw [Real.exp_sub,Real.exp_log Rp,Real.exp_log rp];field_simp
    rw [←sq,Real.sqrt_sq (mul_nonneg (Real.exp_pos _).le rp.le)]
  rw [norm] at cmp
  change c-inner ℝ (X (G.Ψ z)) n≤C*Real.exp (D/4)*(c-inner ℝ (X (G.Ψ x)) n) at cmp
  have bound:=cmp.trans (mul_le_mul_of_nonneg_left base (mul_nonneg cn (Real.exp_pos _).le))
  have power:Real.exp (D/4)≤Real.exp (D/2):=Real.exp_le_exp.mpr (by linarith)
  have cmp2:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left power cn) (mul_nonneg an.le rp.le)
  have fixed:C*Real.exp (D/2)*(A*r)=C*A*Real.sqrt (R*r):=by rw [←fact];ring
  rw [fixed] at cmp2
  have pos:=positive z zU
  change |inner ℝ (X (G.Ψ z)) n-c|<η
  rw [abs_of_neg (by linarith only [pos])]
  linarith only [bound,cmp2,test]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_one_sided_true_physical_path_window_of_fixed_budget_around_an_aligned_macroscopic_spiral_core_forces_all_its_central_rays_at_each_fixed_interior_radius_into_an_arbitrarily_thin_band_below_the_physical_ceiling
