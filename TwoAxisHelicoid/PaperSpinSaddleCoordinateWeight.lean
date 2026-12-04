import TwoAxisHelicoid.PaperSpinSaddleBumpProfile
import TwoAxisHelicoid.PaperSpinCoordinateBumpExtension
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric Complex
open scoped Topology ContDiff Manifold
local notation "Rplane" => 𝓘(ℝ,ℂ)
variable {Y:Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y]

def spinSaddlePlaneWeight (a:ℝ) (i:Bool) (z:ℂ):ℝ :=
  if i then spinSaddleBump a z.im*spinSaddleBump (3*a) z.re else spinSaddleBump a z.re*spinSaddleBump (3*a) z.im
theorem spin_saddle_weight_smooth (a:ℝ) (i:Bool):ContDiff ℝ ∞ (spinSaddlePlaneWeight a i) := by
  cases i
  · exact ((spinSaddleBump_smooth a).comp Complex.reCLM.contDiff).mul ((spinSaddleBump_smooth _).comp Complex.imCLM.contDiff)
  · exact ((spinSaddleBump_smooth a).comp Complex.imCLM.contDiff).mul ((spinSaddleBump_smooth _).comp Complex.reCLM.contDiff)
theorem spin_saddle_weight_bounds (a:ℝ) (i:Bool) (z:ℂ):spinSaddlePlaneWeight a i z∈Icc 0 1 := by
  have m (x y:ℝ):spinSaddleBump a x*spinSaddleBump (3*a) y∈Icc 0 1 :=
    ⟨mul_nonneg (spinSaddleBump_bounds _ _).1 (spinSaddleBump_bounds _ _).1,
      (mul_le_of_le_one_left (spinSaddleBump_bounds _ _).1 (spinSaddleBump_bounds _ _).2).trans (spinSaddleBump_bounds _ _).2⟩
  cases i <;> exact m _ _
theorem spin_saddle_weight_plateau {a:ℝ} (ap:0<a) (i:Bool) (z:ℂ) (small:‖z‖≤a):spinSaddlePlaneWeight a i z=1 := by
  have re:=z.abs_re_le_norm.trans small
  have im:=z.abs_im_le_norm.trans small
  have le:a≤3*a := by linarith
  cases i <;> simp only [spinSaddlePlaneWeight,Bool.false_eq_true,ite_false,ite_true,
    spinSaddleBump_plateau ap re,spinSaddleBump_plateau ap im,
    spinSaddleBump_plateau (by positivity:0<3*a) (re.trans le),spinSaddleBump_plateau (by positivity:0<3*a) (im.trans le),one_mul]
theorem spin_saddle_weight_off {a:ℝ} (ap:0<a) (i:Bool) (z:ℂ) (large:7*a≤‖z‖):spinSaddlePlaneWeight a i z=0 := by
  have v (x y:ℝ) (soc:‖z‖^2=x^2+y^2):spinSaddleBump a x*spinSaddleBump (3*a) y=0 := by
    by_cases h:2*a≤|x|
    · simp [spinSaddleBump_zero ap h]
    · have yy:2*(3*a)≤|y| := by
        by_contra! yi
        have xi:=lt_of_not_ge h
        have lx:=mul_self_le_mul_self (abs_nonneg x) xi.le
        have ly:=mul_self_le_mul_self (abs_nonneg y) yi.le
        have lg:=mul_self_le_mul_self (show 0≤7*a by positivity) large
        nlinarith [sq_abs x,sq_abs y,sq_pos_of_pos ap]
      rw [spinSaddleBump_zero (by positivity) yy,mul_zero]
  have soc:‖z‖^2=z.re^2+z.im^2 := by rw [Complex.sq_norm,Complex.normSq_apply];ring
  cases i
  · exact v _ _ soc
  · exact v _ _ (soc.trans (add_comm _ _))

theorem spin_actual_saddle_weight (c:PartialDiffeomorph Rplane Rplane Y ℂ ∞)
    {R a:ℝ} (disk:c.target=ball 0 R) (ap:0<a) (small:7*a<R) {p:Y} (pc:p∈c.source) (at0:c p=0) (i:Bool) :
    ∃ w:Y→ℝ,ContMDiff Rplane 𝓘(ℝ) ∞ w ∧ (∀y,w y∈Icc 0 1) ∧ (w =ᶠ[𝓝 p] 1) ∧
      (∀y∈c.source,w y=spinSaddlePlaneWeight a i (c y)) ∧ ∀y∉c.source,w y=0 := by
  obtain ⟨w,sw,inside,outside⟩:=spin_extend_coordinate_bump c (disk ▸ closedBall_subset_ball small)
    _ (spin_saddle_weight_smooth a i) (spin_saddle_weight_off ap i)
  refine ⟨w,sw,?_,?_,inside,fun y ys=>(outside y ys).self_of_nhds⟩
  · intro y
    by_cases ys:y∈c.source
    · rw [inside y ys];exact spin_saddle_weight_bounds _ _ _
    · rw [(outside y ys).self_of_nhds];exact ⟨le_rfl,zero_le_one⟩
  · have cen:‖c p‖<a := by simpa only [at0,norm_zero] using ap
    filter_upwards [c.open_source.mem_nhds pc,((c.toOpenPartialHomeomorph.continuousAt pc).norm) (Iio_mem_nhds cen)] with y ys h
    exact (inside y ys).trans (spin_saddle_weight_plateau ap i (c y) (le_of_lt h))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_actual_saddle_weight
