import TwoAxisHelicoid.PaperTheSecondGenuineOriginalSheetIsAClassicalMinimalGraphInEveryLocalCartesianPolarChart
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex Matrix InnerProductSpace
open scoped Matrix Topology RealInnerProductSpace ContDiff Manifold

def centralMaterialPolarInverse (φ:ℝ)(w:ℂ):ℝ×ℝ:=(‖w‖,φ+Complex.arg (w*Complex.exp (-(φ:ℂ)*I)))

theorem a_cartesian_disk_about_a_central_original_spiral_ray_has_a_quantified_continuous_polar_inverse
    (φ:ℝ){r:ℝ}(rp:0<r) :
    let z:ℂ:=(r:ℂ)*Complex.exp ((φ:ℂ)*I)
    let xy:=centralMaterialPolarInverse φ
    xy z=(r,φ) ∧ ContinuousOn xy (ball z (r/4)) ∧
    (∀w,((xy w).1:ℂ)*Complex.exp (((xy w).2:ℂ)*I)=w) ∧
    ∀w∈ball z (r/4),3*r/4<(xy w).1 ∧ (xy w).1<5*r/4 ∧ |(xy w).2-φ|<Real.pi/2:=by
  intro z xy
  let E:=Complex.exp (-(φ:ℂ)*I)
  have cancel:Complex.exp ((φ:ℂ)*I)*E=1:=by
    dsimp only [E];rw [←Complex.exp_add,show (φ:ℂ)*I+ -(φ:ℂ)*I=0 by ring,Complex.exp_zero]
  have en:‖E‖=1:=by
    change ‖Complex.exp (-(φ:ℂ)*I)‖=1
    rw [show -(φ:ℂ)*I=((-φ:ℝ):ℂ)*I by push_cast;ring,Complex.norm_exp_ofReal_mul_I]
  have ze:z*E=(r:ℂ):=by dsimp only [z];rw [mul_assoc,cancel,mul_one]
  have zn:‖z‖=r:=by simp only [z,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp]
  have pos(w:ℂ)(hw:w∈ball z (r/4)):0<(w*E).re:=by
    have hd:‖w*E-(r:ℂ)‖<r/4:=by rw [←ze,←sub_mul,norm_mul,en,mul_one];simpa only [dist_eq_norm] using mem_ball.mp hw
    have hr: |(w*E).re-r|<r/4:=by simpa only [Complex.sub_re,Complex.ofReal_re] using (Complex.abs_re_le_norm (w*E-r)).trans_lt hd
    linarith only [(abs_lt.mp hr).1,rp]
  constructor
  · change (‖z‖,φ+Complex.arg (z*E))=(r,φ)
    rw [zn,ze,Complex.arg_ofReal_of_nonneg rp.le,add_zero]
  refine ⟨?_,?_,?_⟩
  · intro w hw
    apply ContinuousAt.continuousWithinAt
    change ContinuousAt (fun w:ℂ=>(‖w‖,φ+Complex.arg (w*E))) w
    exact continuous_norm.continuousAt.prodMk (continuousAt_const.add ((Complex.continuousAt_arg (Or.inl (pos w hw))).comp (f:=fun v:ℂ=>v*E) (continuousAt_id.mul continuousAt_const)))
  · intro w
    have hw:=spatialGraphProjection_otherHalfBandMap (otherHalfLocalPolarInv φ (euclideanGraph (fun _=>0) w))
    rw [otherHalfLocalPolarInv_right_inv] at hw
    exact hw.symm
  · intro w hw
    have diff:|‖w‖-r|<r/4:=by
      have h:‖w-z‖<r/4:=by simpa only [dist_eq_norm] using mem_ball.mp hw
      simpa only [zn] using (abs_norm_sub_norm_le w z).trans_lt h
    have p: |Complex.arg (w*E)|<Real.pi/2:=Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (pos w hw))
    change 3*r/4<‖w‖ ∧ ‖w‖<5*r/4 ∧ |φ+Complex.arg (w*E)-φ|<Real.pi/2
    rw [add_sub_cancel_left]
    exact ⟨by linarith only [(abs_lt.mp diff).1],by linarith only [(abs_lt.mp diff).2],p⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_cartesian_disk_about_a_central_original_spiral_ray_has_a_quantified_continuous_polar_inverse
