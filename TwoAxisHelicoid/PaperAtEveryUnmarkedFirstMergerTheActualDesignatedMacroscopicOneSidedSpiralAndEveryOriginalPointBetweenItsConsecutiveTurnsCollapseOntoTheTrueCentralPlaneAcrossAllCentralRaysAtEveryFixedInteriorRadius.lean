import TwoAxisHelicoid.PaperEveryTrueOneSidedPhysicalPathWindowAroundAnAlignedOriginalMacroscopicSpiralCoreForcesTheEntireCentralAngularPartOfItsSpecifiedSpiralToCollapseOntoTheActualCeilingAtEveryFixedInteriorRadius
import TwoAxisHelicoid.PaperAOneSidedIntrinsicWindowAroundTheOwnCoreOfEverySufficientlyShallowFixedTurnMacroscopicSpiralAlignsItsActualFrameWithTheSupportingPlaneUniformlyOverAllSmallInnerRadii
import TwoAxisHelicoid.PaperOneSequenceOfActualMacroscopicFirstMergerSpiralCoresHasDivergentCurvatureAndAbsoluteCompanionHeightAndExpandingOneSidedRiemannianBallsEscapingAllOriginalCompactSets
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex Matrix InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace Manifold
theorem each_genuine_first_merger_has_arbitrarily_many_turns_of_its_designated_one_sided_macroscopic_spiral_whose_actual_core_accessible_central_rays_and_all_original_material_between_two_consecutive_turns_collapse_uniformly_onto_its_true_central_plane :
    ∃W>0,∀{s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {m:E3},IsFlatBlowdownPlane D.atlas m 0→∀{ν:E3→E3},IsGeometricUnitNormalField s.image ν→
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    let κ:=fun i=>surfaceCurvatureScale (fun q=>a i • s.position q)
    ∃n:E3,(n=m ∨ n= -m) ∧ IsFlatBlowdownPlane D.atlas n 0 ∧ ∃w∈D.P,inner ℝ w n=0 ∧ ‖w‖=1 ∧
    ∀{M:ℕ},24≤M→∀slope>0,∃σ L C:ℝ,0<σ ∧ σ ≤ slope ∧ 0<L ∧ 1≤C ∧
      ∃(p:ℕ→s.carrier)(S:ℕ→ℝ),Tendsto S (D.l:Filter ℕ) atTop ∧
        Tendsto (fun i=>X i (p i)) (D.l:Filter ℕ) (𝓝 w) ∧ Tendsto (fun i=>κ i (p i)) (D.l:Filter ℕ) atTop ∧
        (∀ᶠ i in (D.l:Filter ℕ),Nonempty (OppositelyOrientedOriginalInterleavingSheets s ν (a i) (p i) (C/κ i (p i)) L M σ)) ∧
        ∀R>0,Real.log R+W<Real.log L→∀η>0,∀ᶠ i in (D.l:Filter ℕ),
        ∀Q:OppositelyOrientedOriginalInterleavingSheets s ν (a i) (p i) (C/κ i (p i)) L M σ,
        let G:=Q.first
        let mark:=fun θ:ℝ=>G.Ψ (⟨Real.log R,θ⟩:ℂ)
        let J:=Ioo (G.α+W) (G.α+2*Real.pi*(M:ℝ)-W)
        (∀θ∈J,|inner ℝ (X i (mark θ)) n|<η ∧
          HasShortPhysicalPath (X i) (p i) (mark θ) (2*((4*Real.pi*(M:ℝ)+2*Real.exp 1+4)*L+1))) ∧
        ∀θ∈J,θ+2*Real.pi∈J→∀v:s.carrier,X i v∈segment ℝ (X i (mark θ)) (X i (mark (θ+2*Real.pi)))→|inner ℝ (X i v) n|<η:=by
  obtain ⟨W,wp,flatten⟩:=a_one_sided_true_physical_path_window_of_fixed_budget_around_an_aligned_macroscopic_spiral_core_forces_all_its_central_rays_at_each_fixed_interior_radius_into_an_arbitrarily_thin_band_below_the_physical_ceiling
  refine ⟨W,wp,?_⟩
  intro s core a D m flat ν normal X κ
  obtain ⟨n,sg,fn,w,ws,wh,wu,_,_,_,_,_,cores⟩:=one_sequence_of_genuine_first_merger_spiral_cores_has_divergent_curvature_and_absolute_companion_height_and_growing_one_sided_original_riemannian_balls D flat normal
  refine ⟨n,sg,fn,w,ws,wh,wu,?_⟩
  intro M count slope sp
  let V:=2+2*Real.pi*(M:ℝ)
  have vp:0<V:=by dsimp only [V];positivity
  let τ:=min slope (min (1/4:ℝ) (1/(8*V)))
  have τp:0<τ:=lt_min sp (lt_min (by norm_num) (div_pos zero_lt_one (mul_pos (by norm_num) vp)))
  obtain ⟨σ,L,C,σp,σt,Lp,Cb,p,S,grow,ow,curv,_,raw⟩:=cores count τ τp
  have σ₀:σ≤1/4:=(σt.trans (min_le_right _ _)).trans (min_le_left _ _)
  have σ₁:σ≤1/(8*V):=(σt.trans (min_le_right _ _)).trans (min_le_right _ _)
  have small:σ^2≤1/4:=by nlinarith only [sq_nonneg σ,mul_self_le_mul_self σp.le σ₀]
  have tiny:σ*V≤1/8:=by have h:=(le_div_iff₀ (mul_pos (by norm_num:0<(8:ℝ)) vp)).mp σ₁;linarith only [h]
  have cap:∀ᶠ i in (D.l:Filter ℕ),∀q:s.carrier,HasShortPhysicalPath (X i) (p i) q (S i) → inner ℝ (X i q) n < (S i)⁻¹:=raw.mono (fun i h q route=>(h.2.2.2 q (Or.inl route)).2)
  refine ⟨σ,L,C,σp,σt.trans (min_le_left _ _),Lp,Cb,p,S,grow,ow,curv,raw.mono (fun _ h=>h.2.2.1),?_⟩
  intro R Rp out η ep
  obtain ⟨d,dp,tilt⟩:=a_single_true_one_sided_physical_path_window_at_the_core_of_a_sufficiently_shallow_fixed_turn_anchored_spiral_aligns_its_actual_frame_with_the_physical_supporting_plane (show 1≤M by omega) Lp σp.le small tiny
  obtain ⟨b,bp,close⟩:=flatten M σp.le small Rp out Lp (η/2) (half_pos ep)
  let l:=fun i=>C/κ i (p i)
  have cp:0<C:=zero_lt_one.trans_le Cb
  have lz:Tendsto l (D.l:Filter ℕ) (𝓝 0):=by simpa only [l,κ,div_eq_mul_inv,mul_zero,Function.comp_apply,Function.comp_def] using (tendsto_inv_atTop_zero.comp curv).const_mul C
  have anchor:Tendsto (fun i=>inner ℝ (X i (p i)) n) (D.l:Filter ℕ) (𝓝 0):=by simpa only [wh] using ow.inner (𝕜:=ℝ) (tendsto_const_nhds (x:=n))
  have ceil:Tendsto (fun i=>(S i)⁻¹) (D.l:Filter ℕ) (𝓝 0):=tendsto_inv_atTop_zero.comp grow
  have diff:Tendsto (fun i=>|inner ℝ (X i (p i)) n-(S i)⁻¹|) (D.l:Filter ℕ) (𝓝 0):=by simpa only [sub_zero,abs_zero] using (anchor.sub ceil).abs
  have RL:= (Real.log_lt_log_iff Rp Lp).mp (show Real.log R<Real.log L by linarith only [out,wp])
  let K:=2*((4*Real.pi*(M:ℝ)+2*Real.exp 1+4)*L+1)
  filter_upwards [lz.eventually_lt_const dp,lz.eventually_lt_const bp,lz.eventually_lt_const Rp,diff.eventually_lt_const dp,diff.eventually_lt_const bp,ceil.eventually_lt_const (half_pos ep),curv.eventually_gt_atTop 0,grow.eventually_gt_atTop K,grow.eventually_gt_atTop 0,cap] with i ld lb lr ad ab low cu wide bot side
  intro Q G mark J
  have lp:0<l i:=div_pos cp cu
  have ceiling(v:s.carrier)(path:HasShortPhysicalPath (X i) (p i) v K):inner ℝ (X i v) n<(S i)⁻¹:=side v (path.mono wide.le)
  have T:=tilt s (D.marks.positive i) (p i) lp ld G fn.1 ((S i)⁻¹) ad ceiling
  have near:=close s (D.marks.positive i) (p i) lp lb G fn.1 T ((S i)⁻¹) ab ceiling
  have full(θ:ℝ)(member:θ∈J):|inner ℝ (X i (mark θ)) n|<η:=by
    have h:=abs_lt.mp (near θ member)
    change -(η/2) < inner ℝ (X i (mark θ)) n-(S i)⁻¹ ∧ inner ℝ (X i (mark θ)) n-(S i)⁻¹<η/2 at h
    exact abs_lt.mpr ⟨by linarith only [h.1,inv_pos.mpr bot,ep],by linarith only [h.2,low]⟩
  refine ⟨?_,?_⟩
  · intro θ θj
    refine ⟨full θ θj,all_material_points_of_a_genuine_anchored_original_small_slope_multigraph_are_reached_from_its_own_core_with_one_true_physical_path_budget_independent_of_its_inner_radius_and_physical_dilation s (D.marks.positive i) lp (lr.trans RL) small G _ ?_⟩
    exact ⟨Real.log_lt_log (div_pos lp (by norm_num)) (by linarith only [lr,lp]),Real.log_lt_log Rp RL,by linarith only [θj.1,wp],by linarith only [θj.2,wp]⟩
  · intro θ θj nextAngle v ⟨a₀,a₁,p₀,p₁,sum,same⟩
    have first:=abs_lt.mp (full θ θj)
    have last:=abs_lt.mp (full _ nextAngle)
    have eq:=congrArg (fun y:E3=>inner ℝ y n) same
    change inner ℝ (a₀ • X i (mark θ)+a₁ • X i (mark (θ+2*Real.pi))) n=inner ℝ (X i v) n at eq
    rw [inner_add_left] at eq
    rw [show inner ℝ (a₀ • X i (mark θ)) n = a₀*inner ℝ (X i (mark θ)) n from real_inner_smul_left _ _ _,show inner ℝ (a₁ • X i (mark (θ+2*Real.pi))) n = a₁*inner ℝ (X i (mark (θ+2*Real.pi))) n from real_inner_smul_left _ _ _] at eq
    apply abs_lt.mpr
    rcases p₀.eq_or_lt with zero|pos
    · rw [←zero,zero_add] at sum;rw [←zero,zero_mul,zero_add,sum,one_mul] at eq
      simpa only [←eq] using last
    obtain ⟨A,B⟩:=first
    obtain ⟨E,F⟩:=last
    constructor
    · nlinarith only [eq,mul_lt_mul_of_pos_left A pos,mul_le_mul_of_nonneg_left E.le p₁,show (a₀+a₁)*(-η)= -η by rw [sum,one_mul]]
    · nlinarith only [eq,mul_lt_mul_of_pos_left B pos,mul_le_mul_of_nonneg_left F.le p₁,show (a₀+a₁)*η=η by rw [sum,one_mul]]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.each_genuine_first_merger_has_arbitrarily_many_turns_of_its_designated_one_sided_macroscopic_spiral_whose_actual_core_accessible_central_rays_and_all_original_material_between_two_consecutive_turns_collapse_uniformly_onto_its_true_central_plane
