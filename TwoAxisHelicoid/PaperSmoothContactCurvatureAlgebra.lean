import TwoAxisHelicoid.PaperConformalPhysicalFrameExpansion
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace
/-- A critical height--conjugate combination detects both physical normal
second jets. Tangential second derivatives cancel by conformality and
the first-jet critical equations. -/
theorem conical_normal_second_jet_estimate (A B P Q m w:E3){g t H:ℝ}
    (gp:0<g)(aa:inner ℝ A A=g)(bb:inner ℝ B B=g)(ab:inner ℝ A B=0)
    (unit:‖m‖=1)(wn:3/4≤‖w‖)(ts:|t|≤1/8)(hp:0≤H)
    (cross₁:inner ℝ P A=inner ℝ Q B)(cross₂:inner ℝ P B= -inner ℝ Q A)
    (crit₁:inner ℝ A w=t*inner ℝ B m)(crit₂:inner ℝ B w= -t*inner ℝ A m)
    (s₁:|inner ℝ P w-t*inner ℝ Q m|≤H*g)(s₂:|inner ℝ Q w+t*inner ℝ P m|≤H*g):
    let N:=coordinateToEuclidean (unitCrossNormal (surfaceCartesianEquiv A) (surfaceCartesianEquiv B))
    Real.sqrt ((inner ℝ P N)^2+(inner ℝ Q N)^2)/g≤4*H:=by
  intro N
  obtain ⟨_,_,_,ex⟩:=physical_conformal_frame_expansion A B gp aa bb ab
  have wform:=ex w w
  have mform:=ex m m
  change inner ℝ w w=(inner ℝ w A*inner ℝ A w+inner ℝ w B*inner ℝ B w)/g+inner ℝ w N*inner ℝ N w at wform
  change inner ℝ m m=(inner ℝ m A*inner ℝ A m+inner ℝ m B*inner ℝ B m)/g+inner ℝ m N*inner ℝ N m at mform
  rw [real_inner_self_eq_norm_sq,real_inner_comm A w,real_inner_comm B w,real_inner_comm N w,crit₁,crit₂] at wform
  rw [real_inner_self_eq_norm_sq,unit,one_pow,real_inner_comm A m,real_inner_comm B m,real_inner_comm N m] at mform
  have normalEq:‖w‖^2=t^2*(1-(inner ℝ N m)^2)+(inner ℝ N w)^2:=by
    linear_combination wform - t^2 * mform
  have wlow:(1/4:ℝ)≤(inner ℝ N w)^2:=by
    have tbd:=sq_le_sq' (abs_le.mp ts).1 (abs_le.mp ts).2
    nlinarith [normalEq,sq_nonneg (t*inner ℝ N m),sq_nonneg (‖w‖-3/4),sq_le_sq' (show -‖w‖≤(3/4:ℝ) by linarith [norm_nonneg w]) wn]
  have first:inner ℝ P w-t*inner ℝ Q m=inner ℝ P N*inner ℝ N w-t*(inner ℝ Q N*inner ℝ N m):=by
    rw [ex P w,ex Q m,crit₁,crit₂,cross₁,cross₂];ring
  have second:inner ℝ Q w+t*inner ℝ P m=inner ℝ Q N*inner ℝ N w+t*(inner ℝ P N*inner ℝ N m):=by
    rw [ex Q w,ex P m,crit₁,crit₂,cross₁,cross₂];ring
  have b₁: (inner ℝ P w-t*inner ℝ Q m)^2≤(H*g)^2:=sq_le_sq' (abs_le.mp s₁).1 (abs_le.mp s₁).2
  have b₂: (inner ℝ Q w+t*inner ℝ P m)^2≤(H*g)^2:=sq_le_sq' (abs_le.mp s₂).1 (abs_le.mp s₂).2
  rw [first] at b₁
  rw [second] at b₂
  let D:=(inner ℝ P N)^2+(inner ℝ Q N)^2
  have dp:0≤D:=by dsimp [D];positivity
  have e:D*((inner ℝ N w)^2+(t*inner ℝ N m)^2)≤2*(H*g)^2:=by
    dsimp [D];nlinarith only [b₁,b₂]
  have low:=mul_le_mul_of_nonneg_left (wlow.trans (le_add_of_nonneg_right (sq_nonneg (t*inner ℝ N m)))) dp
  have bound:D≤(4*H*g)^2:=by nlinarith [sq_nonneg (H*g)]
  apply (div_le_iff₀ gp).mpr
  exact (Real.sqrt_le_iff.mpr ⟨by positivity,bound⟩)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.conical_normal_second_jet_estimate
