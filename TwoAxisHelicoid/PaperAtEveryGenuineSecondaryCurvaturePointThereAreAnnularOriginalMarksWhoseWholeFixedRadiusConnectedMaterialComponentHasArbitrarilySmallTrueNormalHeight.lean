import TwoAxisHelicoid.PaperEachTrueSecondarySingularityHasOneSequenceOfMaterialCentersBearingOriginalAlignedMacroscopicSpiralsOfEverySlopeWithVanishingRelativeInnerRadiusAndDivergingRelativeOuterRadius
import TwoAxisHelicoid.PaperAlignedTrueOriginalSpiralSectorsInAnySecondaryFrameHaveExplicitUniformNormalizedHeightCurvatureAndUnorientedNormalBoundsOnEveryFixedPolarAnnulus
import TwoAxisHelicoid.PaperEveryActualComponentMeetingTheMiddleOfAnOriginalLogarithmicQuarterDiskInASmallMovingSpatialBallIsTrappedInTheSameTrueMaterialPatch
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- A fixed ball on the annulus about a genuine secondary curvature
concentration has a whole connected component of arbitrarily small
height, consisting of actual points in one uniform log-quarter patch. -/
theorem near_every_true_secondary_curvature_singularity_one_whole_fixed_radius_material_component_in_its_unit_annulus_has_arbitrarily_small_true_height
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {w n:E3}(nz:w≠0)(wh:inner ℝ w n=0)(flat:IsFlatBlowdownPlane D.atlas n 0)
    {ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    {t:ℕ→ℝ}{o:ℕ→E3}(tp:∀ᶠ i in (D.l:Filter ℕ),0<t i)(tz:Tendsto t (D.l:Filter ℕ) (𝓝 0))(ow:Tendsto o (D.l:Filter ℕ) (𝓝 w))
    {x:E3}(xs:x∈ActualSecondaryCurvatureConcentrations s a t o (D.l:Filter ℕ)):
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    let Z:=fun i (q:s.carrier)=>(t i)⁻¹ • (X i q-o i)
    ∀ε>0,ε≤1 → ∀ᶠ i in (D.l:Filter ℕ),∃p:s.carrier,1/2≤dist (Z i p) x ∧ dist (Z i p) x≤3 ∧
      ∀q∈connectedComponentIn ((Z i) ⁻¹' ball (Z i p) (1/16)) p,|inner ℝ (Z i q-x) n|<ε := by
  intro X Z ε ep es
  obtain ⟨v,vw,all⟩:=every_true_secondary_singularity_has_same_filter_original_cores_with_aligned_macroscopic_graphs_of_all_slopes_and_arbitrarily_many_turns_on_all_secondary_scales D nz wh flat normal tp tz ow xs
  change Tendsto (fun i=>Z i (v i)) (D.l:Filter ℕ) (𝓝 x) at vw
  let F:=5+2*Real.pi*(24:ℝ)
  have F1:1≤F:=by dsimp [F];linarith only [Real.pi_pos]
  have Fp:0<F:=zero_lt_one.trans_le F1
  obtain ⟨σ,L,ρ,sp,sm,lp,ρp,ratio,rows⟩:=all 24 (by norm_num) (ε/(16*F)) (by positivity)
  have sF:σ*F≤ε/16:=by
    linarith only [(le_div_iff₀ (by positivity:0<16*F)).mp sm,show σ*(16*F)=16*(σ*F) by ring]
  have s1:σ≤ε/16:=by linarith only [sF,mul_le_mul_of_nonneg_left F1 sp.le]
  let A:=σ*(4+2*Real.pi*(24:ℝ))
  have An:0≤A:=by dsimp [A];positivity
  have ss:0≤3+σ*(2*Real.pi*(24:ℝ)):=by positivity
  have sK:3+σ*(2*Real.pi*(24:ℝ))≤F:=by
    have bound:σ≤1:=by linarith only [s1,es]
    dsimp only [F]
    linarith only [mul_le_mul_of_nonneg_right bound (show 0≤2*Real.pi*(24:ℝ) by positivity)]
  have outer:Tendsto (fun i=>2*t i) (D.l:Filter ℕ) (𝓝 0):=by simpa using tz.const_mul 2
  have smallInner:Tendsto (fun i=>F*(ρ i/t i)) (D.l:Filter ℕ) (𝓝 0):=by simpa using ratio.const_mul F
  filter_upwards [tp,rows,outer.eventually_lt_const lp,ratio.eventually_lt_const (by norm_num:0<(1/2:ℝ)),smallInner.eventually_lt_const (show 0<ε/8 by positivity),Metric.tendsto_nhds.mp vw (ε/8) (by positivity)] with i pos ⟨G,align,_⟩ out small thin near
  have half:ρ i<t i*(1/2):=by rw [mul_comm];exact (div_lt_iff₀ pos).mp small
  have low:ρ i≤‖(t i:ℂ)‖:=by rw [Complex.norm_real,Real.norm_of_nonneg pos.le];linarith only [half,pos]
  have high:2*‖(t i:ℂ)‖<L:=by rwa [Complex.norm_real,Real.norm_of_nonneg pos.le]
  obtain ⟨u,proj,re,window,radial⟩:=every_intermediate_horizontal_point_has_an_interior_log_quarter_disk (α:=G.α) (ρp i) (by norm_num:2≤24) (t i:ℂ) low high
  have eu:‖Complex.exp u‖=t i:=by rw [proj,Complex.norm_real,Real.norm_of_nonneg pos.le]
  have eR:Real.exp u.re=t i:=by rwa [←Complex.norm_exp]
  let p:=G.Ψ u
  have up:=window (mem_closedBall_self (by norm_num:(0:ℝ)≤1/4))
  have wd:ρ i<L:=by linarith only [half,out,pos]
  have ln:Real.log (ρ i)≤u.re:=by simpa only [Real.log_exp] using Real.log_le_log (ρp i) (show ρ i≤Real.exp u.re by rw [eR];linarith only [half,pos])
  have cone:=every_point_of_an_aligned_original_anchored_spiral_has_true_height_bounded_by_its_polar_radius_times_the_total_tilt_plus_the_anchoring_error G (ρp i) wd sp.le flat.1 align up ln
  have ksmall:(3+σ*(2*Real.pi*(24:ℝ)))*(ρ i/t i)<ε/8:=(mul_le_mul_of_nonneg_right sK (div_nonneg (ρp i).le pos.le)).trans_lt thin
  have rmin:1≤dist (Z i p) (Z i (v i)) ∧ dist (Z i p) (Z i (v i))≤2:=by
    have lower:=cone.2.2.1
    have upper:=cone.2.2.2.1
    change Real.exp u.re≤‖X i p-X i (v i)‖ at lower
    change ‖X i p-X i (v i)‖≤Real.exp u.re+(3*ρ i+σ*(2*Real.pi*(24:ℝ)*ρ i+Real.exp u.re)) at upper
    rw [eR] at lower upper
    have distZ:dist (Z i p) (Z i (v i))=‖X i p-X i (v i)‖/t i:=by
      dsimp only [Z];rw [dist_smul₀,Real.norm_of_nonneg (inv_pos.mpr pos).le,dist_sub_right,dist_eq_norm,div_eq_inv_mul]
    rw [distZ,le_div_iff₀ pos,div_le_iff₀ pos,one_mul]
    refine ⟨lower,?_⟩
    have k:(3+σ*(2*Real.pi*(24:ℝ)))*ρ i<(ε/8)*t i:=by
      apply (div_lt_iff₀ pos).mp
      rwa [mul_div_assoc]
    linarith only [upper,k,mul_le_mul_of_nonneg_right s1 pos.le,mul_le_mul_of_nonneg_right es pos.le,pos,
      show t i+(3*ρ i+σ*(2*Real.pi*(24:ℝ)*ρ i+t i))=t i+(3+σ*(2*Real.pi*(24:ℝ)))*ρ i+σ*t i by ring]
  refine ⟨p,by linarith only [rmin.1,dist_triangle (Z i p) x (Z i (v i)),dist_comm x (Z i (v i)),near,es],
    by linarith only [rmin.2,dist_triangle (Z i p) (Z i (v i)) x,near,es],?_⟩
  have room:dist (Z i p) (Z i p)+1/16≤(3/16:ℝ)*‖Complex.exp u‖/t i:=by rw [dist_self,eu,mul_div_cancel_right₀ _ pos.ne'];norm_num
  have capture:=any_material_component_in_a_spatial_ball_meeting_the_middle_of_a_true_log_quarter_disk_and_missing_its_rim_is_contained_in_its_open_original_patch (D.marks.positive i) pos (o i) (Z i p) G u window room
  intro q hq
  obtain ⟨z,zu,rfl⟩:=capture hq
  have zc:=ball_subset_closedBall zu
  have above:t i*(1/2)≤Real.exp z.re:=by simpa only [Complex.norm_real,Real.norm_of_nonneg pos.le,mul_one_div] using radial z zc
  have below:Real.exp z.re≤t i*2:=by
    have gap:=((Complex.abs_re_le_norm (z-u)).trans (show ‖z-u‖≤1/4 by simpa only [dist_eq_norm] using mem_closedBall.mp zc))
    have reGap:z.re≤u.re+1/4:=by simp only [Complex.sub_re] at gap;linarith only [(abs_le.mp gap).2]
    have expbound:Real.exp (1/4)≤2:=by
      have h:=Real.abs_exp_sub_one_le (x:=1/4) (by norm_num)
      norm_num at h
      linarith only [(abs_le.mp h).2]
    exact (Real.exp_le_exp.mpr reGap).trans (by rw [Real.exp_add,eR];exact mul_le_mul_of_nonneg_left expbound pos.le)
  have state:=each_original_anchored_material_spiral_in_its_actual_secondary_zoom_has_quantitative_true_height_curvature_and_normal_bounds_on_every_testing_annulus normal (D.marks.positive i) pos (o i) flat.1 G (ρp i) wd sp.le An align (by norm_num:0<(1/2:ℝ)) half.le (window zc) above below
  have ht:|inner ℝ (Z i (G.Ψ z)-Z i (v i)) n|≤(3+σ*(2*Real.pi*(24:ℝ)))*(ρ i/t i)+(A+σ)*2:=state.1
  have coef:A+σ=σ*F:=by dsimp only [A,F];ring
  have center:=abs_real_inner_le_norm (Z i (v i)-x) n
  rw [flat.1,mul_one,←dist_eq_norm] at center
  rw [show Z i (G.Ψ z)-x=(Z i (G.Ψ z)-Z i (v i))+(Z i (v i)-x) by abel,inner_add_left]
  rw [coef] at ht
  exact (abs_add_le _ _).trans_lt (by linarith only [ht,ksmall,center,sF,near,ep])
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.near_every_true_secondary_curvature_singularity_one_whole_fixed_radius_material_component_in_its_unit_annulus_has_arbitrarily_small_true_height
