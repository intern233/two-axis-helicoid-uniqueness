import TwoAxisHelicoid.PaperConicalHeightFluxMaximizers
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- True, unconstrained smooth contact at high-flux conical points.
The oscillatory penalty equals its exact maximum at a chosen high-flux
witness; its first and second derivatives cost at most a and a squared. -/
theorem smooth_conical_maximizers_of_unbounded_polar_flux
    {W:Set E3}(m:E3)(F:E3→ℝ)(unit:‖m‖=1)
    (side:∀y∈W,0 < inner ℝ y m)(cl:∀y∈closure W,0 < inner ℝ y m → y∈W)
    (ct:ContinuousOn F W){η:ℝ}
    (cap:∀r:ℝ,0<r→∀M:ℝ,∃y∈W,‖y‖≤r ∧ η*‖y‖ ≤ inner ℝ y m ∧ M < |F y|)
    {κ r ε:ℝ}(kp:0<κ)(ke:κ<η)(rp:0<r)(ep:0<ε)(M:ℝ):
    let g(y:E3):=inner ℝ y m-κ*‖y‖
    ∃(a:ℝ)(y:E3),0<a ∧ a<ε ∧ y∈W ∧ 0<‖y‖ ∧ ‖y‖<r ∧ ‖y‖≤1 ∧
      0<g y ∧ M < |F y| ∧ 2<g y+1-Real.cos (a*F y) ∧
      ∀z∈W,‖z‖≤1→g z+1-Real.cos (a*F z)≤g y+1-Real.cos (a*F y):=by
  intro g
  have cg:Continuous g:=(continuous_id.inner continuous_const).sub (continuous_const.mul continuous_norm)
  let A:=closedBall (0:E3) 1∩closure W∩{y:E3|κ*r ≤ inner ℝ y m}
  have ac:IsCompact A:=((isCompact_closedBall (0:E3) 1).inter_right isClosed_closure).inter_right
    (isClosed_le continuous_const (continuous_id.inner continuous_const))
  have aw:A⊆W:=fun y hy=>cl y hy.1.2 ((mul_pos kp rp).trans_le hy.2)
  obtain ⟨B,bd⟩:=(ac.image_of_continuousOn (ct.abs.mono aw)).bddAbove
  let bound:=max (max B M) 1
  have tp:0<bound:=zero_lt_one.trans_le (le_max_right _ _)
  obtain ⟨x,xw,xr,high,huge⟩:=cap 1 zero_lt_one (max (2*bound) (Real.pi/ε))
  have big:2*bound < |F x| :=(le_max_left _ _).trans_lt huge
  have xp:0 < |F x| :=(by linarith:0<2*bound).trans big
  have xn:0<‖x‖:=norm_pos_iff.mpr (by rintro rfl;simpa using side 0 xw)
  let a:=Real.pi/|F x|
  have ap:0<a:=div_pos Real.pi_pos xp
  have small:a<ε:=(div_lt_iff₀ xp).mpr (by
    have h:=((div_lt_iff₀ ep).mp ((le_max_right _ _).trans_lt huge))
    linarith)
  have gx:0<g x:=by dsimp [g];nlinarith [mul_lt_mul_of_pos_right ke xn]
  have peak:Real.cos (a*F x)= -1:=by
    have abs:|a*F x|=Real.pi:=by rw [abs_mul,abs_of_pos ap,div_mul_cancel₀ _ xp.ne']
    rw [←Real.cos_abs,abs,Real.cos_pi]
  let C:=closedBall (0:E3) 1∩closure W∩{y:E3|g x≤g y}
  have cc:IsCompact C:=((isCompact_closedBall (0:E3) 1).inter_right isClosed_closure).inter_right (isClosed_le continuous_const cg)
  have cw:C⊆W:=by
    intro y hy
    have h:=gx.trans_le hy.2
    apply cl y hy.1.2
    dsimp [g] at h
    linarith [mul_nonneg kp.le (norm_nonneg y)]
  let J(y:E3):=g y+1-Real.cos (a*F y)
  have cj:ContinuousOn J C:=(cg.continuousOn.add continuousOn_const).sub (Real.continuous_cos.comp_continuousOn (continuousOn_const.mul (ct.mono cw)))
  have xc:x∈C:=⟨⟨mem_closedBall_zero_iff.mpr xr,subset_closure xw⟩,show g x≤g x from le_rfl⟩
  obtain ⟨y,yc,mx⟩:=cc.exists_isMaxOn ⟨x,xc⟩ cj
  have xy:J x≤J y:=mx xc
  have threshold:2<J y:=by dsimp [J] at xy ⊢;rw [peak] at xy;linarith
  have gl(z:E3)(h:‖z‖≤1):g z≤1:=by
    have b:=real_inner_le_norm z m
    rw [unit,mul_one] at b
    dsimp [g];linarith [mul_nonneg kp.le (norm_nonneg z)]
  have yr:=mem_closedBall_zero_iff.mp yc.1.1
  have gy:=gx.trans_le yc.2
  have flux:bound < |F y| :=by
    by_contra! low
    have angle:a*|F y|≤Real.pi/2:=by
      calc
        _ ≤ a*bound:=mul_le_mul_of_nonneg_left low ap.le
        _ ≤ _:=by dsimp [a];rw [div_mul_eq_mul_div,div_le_iff₀ xp];nlinarith [mul_le_mul_of_nonneg_left big.le Real.pi_pos.le]
    have ang:|a*F y|≤Real.pi/2:=by simpa only [abs_mul,abs_of_pos ap] using angle
    have cos0:=Real.cos_nonneg_of_mem_Icc (abs_le.mp ang)
    dsimp [J] at threshold
    linarith [gl y yr]
  have large:max B M < |F y| :=(le_max_left _ _).trans_lt flux
  have tiny:‖y‖<r:=by
    by_contra! far
    have ya:y∈A:=⟨yc.1,by
      change κ*r ≤ inner ℝ y m
      dsimp [g] at gy
      linarith [mul_le_mul_of_nonneg_left far kp.le]⟩
    exact ((le_max_left _ _).trans_lt large).not_ge (bd (mem_image_of_mem _ ya))
  have yp:0<‖y‖:=norm_pos_iff.mpr (by rintro rfl;simpa using side 0 (cw yc))
  refine ⟨a,y,ap,small,cw yc,yp,tiny,yr,gy,(le_max_right _ _).trans_lt large,threshold,?_⟩
  intro z zw zr
  by_cases gc:g x≤g z
  · exact mx ⟨⟨mem_closedBall_zero_iff.mpr zr,subset_closure zw⟩,gc⟩
  · change J z≤J y
    apply le_trans _ xy
    dsimp [J];rw [peak];linarith [Real.neg_one_le_cos (a*F z)]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.smooth_conical_maximizers_of_unbounded_polar_flux
