import TwoAxisHelicoid.JordanMinimalPatchMaximum
import TwoAxisHelicoid.Vendor.Schoenflies.AccessibleJoin
import TwoAxisHelicoid.Vendor.Schoenflies.Concatenate
import Mathlib.Analysis.Complex.ReImTopology
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Metric Filter Topology Function
open scoped Topology

/-- Both imaginary extrema on a compact vertical fiber of a two-real-
dimensional open map have to occur at the physical boundary. When all
boundary crossings have the same imaginary height, the open interior
cannot cross this vertical line. -/
theorem a_compact_planar_image_with_one_boundary_crossing_value_has_no_interior_point_on_the_same_vertical_line
    (P K:Set ℂ)(op:IsOpen P)(compact:IsCompact K)(incl:P⊆K)
    (c y:ℝ)(edge:∀w∈K,w.re=c→w∉P→w.im=y):
    ∀w∈P,w.re≠c:=by
  intro w wp wc
  let L:=K∩re ⁻¹' ({c}:Set ℝ)
  have lc:IsCompact L:=compact.inter_right (isClosed_singleton.preimage continuous_re)
  have wl:w∈L:=⟨incl wp,wc⟩
  have side (p:ℂ)(pP:p∈P):∃l∈P,∃u∈P,l.re=p.re ∧ u.re=p.re ∧ l.im<p.im ∧ p.im<u.im:=by
    obtain ⟨r,rp,ball⟩:=Metric.isOpen_iff.mp op p pP
    let t:=r/2
    have hp:0<t:=half_pos rp
    have norm:‖I*(t:ℂ)‖=t:=by rw [norm_mul,norm_I,one_mul,norm_real,Real.norm_eq_abs,abs_of_pos hp]
    refine ⟨p-I*(t:ℂ),ball ?_,p+I*(t:ℂ),ball ?_,?_⟩
    · rw [mem_ball,dist_eq_norm,sub_sub_cancel_left,norm_neg,norm];exact half_lt_self rp
    · rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm];exact half_lt_self rp
    · simp [mul_re,mul_im,hp]
  obtain ⟨l,hl,lmin⟩:=lc.exists_isMinOn ⟨w,wl⟩ continuous_im.continuousOn
  obtain ⟨u,hu,umax⟩:=lc.exists_isMaxOn ⟨w,wl⟩ continuous_im.continuousOn
  have yl:l.im=y:=by
    apply edge l hl.1 hl.2
    intro lp
    obtain ⟨q,qp,_,_,qr,_,less,_⟩:=side l lp
    exact less.not_ge (lmin (show q∈L from ⟨incl qp,qr.trans hl.2⟩))
  have yu:u.im=y:=by
    apply edge u hu.1 hu.2
    intro up
    obtain ⟨_,_,q,qp,_,qr,_,more⟩:=side u up
    exact more.not_ge (umax (show q∈L from ⟨incl qp,qr.trans hu.2⟩))
  obtain ⟨v,vp,_,_,vr,_,less,_⟩:=side w wp
  have lb:=lmin (show v∈L from ⟨incl vp,vr.trans wc⟩)
  have ub:=umax wl
  change l.im≤v.im at lb
  change w.im≤u.im at ub
  linarith
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_compact_planar_image_with_one_boundary_crossing_value_has_no_interior_point_on_the_same_vertical_line
