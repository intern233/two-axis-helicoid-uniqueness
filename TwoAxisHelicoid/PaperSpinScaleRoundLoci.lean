import TwoAxisHelicoid.PaperSpinNormalizeHoleRadii
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Metric Complex
open scoped ContDiff Manifold

theorem spin_scale_unit_closedBall {r:ℝ} (rp:0<r):
    (fun z:ℂ=>z*(r:ℂ)) '' closedBall 0 1=closedBall 0 r:=by
  ext w;constructor
  · rintro ⟨z,hz,rfl⟩
    rw [mem_closedBall,dist_zero_right,norm_mul,Complex.norm_real,Real.norm_of_nonneg rp.le]
    calc ‖z‖*r≤1*r:=mul_le_mul_of_nonneg_right (by simpa only [mem_closedBall,dist_zero_right] using hz) rp.le
         _=r:=one_mul _
  · intro hw
    refine ⟨w/(r:ℂ),?_,div_mul_cancel₀ w (Complex.ofReal_ne_zero.mpr rp.ne')⟩
    rw [mem_closedBall,dist_zero_right,norm_div,Complex.norm_real,Real.norm_of_nonneg rp.le]
    exact (div_le_one rp).mpr (by simpa only [mem_closedBall,dist_zero_right] using hw)

theorem spin_scale_unit_sphere {r:ℝ} (rp:0<r):
    (fun z:ℂ=>z*(r:ℂ)) '' sphere 0 1=sphere 0 r:=by
  ext w;constructor
  · rintro ⟨z,hz,rfl⟩
    rw [mem_sphere,dist_zero_right,norm_mul,Complex.norm_real,Real.norm_of_nonneg rp.le,show ‖z‖=1 from by simpa only [mem_sphere,dist_zero_right] using hz,one_mul]
  · intro hw
    refine ⟨w/(r:ℂ),?_,div_mul_cancel₀ w (Complex.ofReal_ne_zero.mpr rp.ne')⟩
    rw [mem_sphere,dist_zero_right,norm_div,Complex.norm_real,Real.norm_of_nonneg rp.le,show ‖w‖=r from by simpa only [mem_sphere,dist_zero_right] using hw,div_self rp.ne']

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_scale_unit_closedBall
#print axioms TwoAxisHelicoid.Paper.spin_scale_unit_sphere
