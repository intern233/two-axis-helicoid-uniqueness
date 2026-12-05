import TwoAxisHelicoid.PaperUpperHalfPlaneGreenKernelOffAnOmittedDisk
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology ComplexConjugate
/-- The disk coordinate centered at an upper-half-plane point has
radial defect bounded by a uniform multiple of the sine of the physical
strip angle, even at either end of the unbounded strip. -/
theorem upper_halfplane_centered_disk_radial_defect_le_sine
    (w c:ℂ)(pw:0<w.im)(pc:0<c.im):
    ‖(w-c)/(w-conj c)‖<1 ∧ 0≤1-‖(w-c)/(w-conj c)‖^2 ∧
    1-‖(w-c)/(w-conj c)‖^2≤(4*c.im*((c.im+‖c‖)/c.im^2))*(w.im/‖w‖):=by
  have d:c.im≤‖w-conj c‖:=by
    have u:=(le_abs_self ((w-conj c).im)).trans (Complex.abs_im_le_norm (w-conj c))
    simp only [sub_im,conj_im] at u;linarith
  have posd:=pc.trans_le d
  have diff:‖w-conj c‖^2-‖w-c‖^2=4*w.im*c.im:=by
    simp only [Complex.sq_norm,Complex.normSq_apply,sub_re,sub_im,conj_re,conj_im]
    ring
  have rise:‖w-c‖<‖w-conj c‖:=by nlinarith [norm_nonneg (w-conj c),mul_pos pw pc]
  have nw:0<‖w‖:=lt_of_lt_of_le pw ((le_abs_self _).trans (Complex.abs_im_le_norm w))
  have tri:‖w‖≤‖w-conj c‖+‖c‖:=by simpa only [sub_add_cancel,norm_conj] using norm_add_le (w-conj c) (conj c)
  have ratio:‖w‖/‖w-conj c‖^2≤(c.im+‖c‖)/c.im^2:=by
    calc
      _≤(‖w-conj c‖+‖c‖)/‖w-conj c‖^2:=div_le_div_of_nonneg_right tri (by positivity)
      _=1/‖w-conj c‖+‖c‖/‖w-conj c‖^2:=by field_simp
      _≤1/c.im+‖c‖/c.im^2:=add_le_add (one_div_le_one_div_of_le pc d)
        (div_le_div_of_nonneg_left (norm_nonneg _) (sq_pos_of_pos pc) (pow_le_pow_left₀ pc.le d 2))
      _=_:=by field_simp
  rw [Complex.norm_div]
  have small:‖w-c‖/‖w-conj c‖<1:=(div_lt_one posd).mpr rise
  have nn:0≤‖w-c‖/‖w-conj c‖:=by positivity
  refine ⟨small,sub_nonneg.mpr (by simpa using pow_le_pow_left₀ nn small.le 2),?_⟩
  calc
    _=(4*c.im*(w.im/‖w‖))*(‖w‖/‖w-conj c‖^2):=by field_simp;linarith only [diff]
    _≤(4*c.im*(w.im/‖w‖))*((c.im+‖c‖)/c.im^2):=mul_le_mul_of_nonneg_left ratio (by positivity)
    _=_:=by ring
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.upper_halfplane_centered_disk_radial_defect_le_sine
