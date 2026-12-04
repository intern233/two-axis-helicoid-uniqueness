import TwoAxisHelicoid.PaperOriginConeConjugateComparison
import Mathlib.Topology.Order.Compact

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- Marked points with diverging flux in a positive cap can be chosen
to maximize conical height against all small changes of flux. Both the
intrinsic length allowance and the allowed conical height error can be
prescribed before choosing the point. -/
theorem conical_height_maximizers_of_unbounded_polar_flux
    {W:Set E3}(m:E3)(F:E3→ℝ)(unit:‖m‖=1)
    (side:∀y∈W,0 < inner ℝ y m)(closureSide:∀y∈closure W,0 < inner ℝ y m → y∈W)
    (ct:ContinuousOn F W)
    {η:ℝ}(cap:∀r:ℝ,0<r→∀M:ℝ,∃y∈W,‖y‖≤r ∧ η*‖y‖ ≤ inner ℝ y m ∧ M < |F y|)
    {κ slope r:ℝ}(kp:0<κ)(ke:κ<η)(lp:0<slope)(rp:0<r)(M:ℝ):
    let g:=fun y:E3=>inner ℝ y m-κ*‖y‖
    ∃y∈W,0<‖y‖ ∧ ‖y‖<r ∧ ‖y‖≤1 ∧ 0<g y ∧ M < |F y| ∧
      ∀z∈W,‖z‖≤1→g y<g z→slope*(g z-g y) < |F y|-|F z|:=by
  let g:=fun y:E3=>inner ℝ y m-κ*‖y‖
  have cg:Continuous g:=(continuous_id.inner continuous_const).sub (continuous_const.mul continuous_norm)
  let A:=closedBall (0:E3) 1∩closure W∩{y:E3|κ*r ≤ inner ℝ y m}
  have ac:IsCompact A:=((isCompact_closedBall (0:E3) 1).inter_right isClosed_closure).inter_right
    (isClosed_le continuous_const (continuous_id.inner continuous_const))
  have aw:A⊆W:=fun y hy=>closureSide y hy.1.2 ((mul_pos kp rp).trans_le hy.2)
  obtain ⟨B,bd⟩:=(ac.image_of_continuousOn (ct.abs.mono aw)).bddAbove
  let T:=max B M+slope+1
  obtain ⟨x,xw,xr,xd,xf⟩:=cap 1 zero_lt_one T
  have xp:0<‖x‖:=norm_pos_iff.mpr (by intro zero;have a:=side x xw;rw [zero,inner_zero_left] at a;exact lt_irrefl _ a)
  have gx:0<g x:=by dsimp [g];nlinarith [mul_lt_mul_of_pos_right ke xp]
  let C:=closedBall (0:E3) 1∩closure W∩{y:E3|g x≤g y}
  have cc:IsCompact C:=((isCompact_closedBall (0:E3) 1).inter_right isClosed_closure).inter_right (isClosed_le continuous_const cg)
  have cw:C⊆W:=by
    intro y hy
    apply closureSide y hy.1.2
    have h:=gx.trans_le hy.2
    dsimp [g] at h
    linarith [mul_nonneg kp.le (norm_nonneg y)]
  let _ : CompactSpace C:=isCompact_iff_compactSpace.mp cc
  let P:Set C:={u|T≤|F (u:E3)|+slope*g (u:E3)}
  have pc:IsClosed P:=isClosed_le continuous_const
    (((ct.abs.mono cw).domRestrict).add (continuous_const.mul (cg.comp continuous_subtype_val)))
  have xc:x∈C:=⟨⟨mem_closedBall_zero_iff.mpr xr,subset_closure xw⟩,show g x≤g x from le_rfl⟩
  have xP:(⟨x,xc⟩:C)∈P:=(by change T≤|F x|+slope*g x;linarith [mul_pos lp gx])
  obtain ⟨y,yp,maximal⟩:=pc.isCompact.exists_isMaxOn ⟨_,xP⟩ (cg.comp continuous_subtype_val).continuousOn
  have yw:=cw y.property
  have yr:‖(y:E3)‖≤1:=mem_closedBall_zero_iff.mp y.property.1.1
  have gy:0<g (y:E3):=gx.trans_le y.property.2
  have py:0<‖(y:E3)‖:=norm_pos_iff.mpr (by intro e;have a:=side _ yw;rw [e,inner_zero_left] at a;exact lt_irrefl _ a)
  have gl:g (y:E3)≤1:=by
    have ih:=abs_real_inner_le_norm (y:E3) m
    rw [unit,mul_one] at ih
    dsimp [g]
    linarith [le_abs_self (inner ℝ (y:E3) m),mul_nonneg kp.le (norm_nonneg (y:E3))]
  have strong:max B M < |F (y:E3)|:=by
    have weighted:T≤|F (y:E3)|+slope*g (y:E3):=yp
    dsimp [T] at weighted
    linarith [mul_le_mul_of_nonneg_left gl lp.le]
  have small:‖(y:E3)‖<r:=by
    by_contra! large
    have ya:(y:E3)∈A:=⟨y.property.1,by
      change κ*r ≤ inner ℝ (y:E3) m
      dsimp [g] at gy
      linarith [mul_le_mul_of_nonneg_left large kp.le]⟩
    exact ((le_max_left B M).trans_lt strong).not_ge (bd (mem_image_of_mem _ ya))
  refine ⟨y,yw,py,small,yr,gy,(le_max_right _ _).trans_lt strong,?_⟩
  intro z zw zr higher
  by_contra! gain
  have cz:z∈C:=⟨⟨mem_closedBall_zero_iff.mpr zr,subset_closure zw⟩,y.property.2.trans higher.le⟩
  have wz:(⟨z,cz⟩:C)∈P:=by
    change T≤|F z|+slope*g z
    have weighted:T≤|F (y:E3)|+slope*g (y:E3):=yp
    change |F (y:E3)|-|F z|≤slope*(g z-g (y:E3)) at gain
    linarith
  exact higher.not_ge (maximal wz)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.conical_height_maximizers_of_unbounded_polar_flux
