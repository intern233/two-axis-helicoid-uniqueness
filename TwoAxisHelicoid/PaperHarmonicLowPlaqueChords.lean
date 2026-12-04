import TwoAxisHelicoid.PaperDiskHarnackNearContact
import TwoAxisHelicoid.PositiveHarmonicDiskGradient

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Topology Metric InnerProductSpace
open scoped Topology

/-- On the inner quarter of a conformal disk, both the size and the
Lipschitz constant of a positive harmonic height are controlled by its
value at the center. -/
theorem positive_harmonic_disk_quarter_height_chords {h:ℂ→ℝ} {d:ℝ}
    (dp:0<d) (harm:HarmonicOnNhd h (ball 0 d)) (pos:∀ z∈ball 0 d,0<h z) :
    (∀ z∈closedBall (0:ℂ) (d/4),h z≤8*h 0) ∧
    ∀ u∈closedBall (0:ℂ) (d/4),∀ v∈closedBall (0:ℂ) (d/4),
      |h v-h u|≤(64*h 0/d)*dist v u := by
  obtain ⟨F,analytic,rep⟩:=harm.exists_analyticOnNhd_ball_re_eq
  have realpart {v:ℂ}(hv:v∈ball 0 d):(F v).re=h v:=rep hv
  have zero:(0:ℂ)∈ball 0 d:=mem_ball_self dp
  have small:closedBall (0:ℂ) (d/4)⊆ball 0 d:=closedBall_subset_ball (by linarith)
  have sub(z:ℂ)(hz:z∈closedBall 0 (d/4)):ball z (d/2)⊆ball 0 d:=by
    intro w hw
    have tri:=dist_triangle w z 0
    have wz:=mem_ball.mp hw
    have zz:=mem_closedBall.mp hz
    exact mem_ball.mpr (by linarith)
  have height(z:ℂ)(hz:z∈closedBall 0 (d/4)):h z≤8*h 0:=by
    have zz:dist (0:ℂ) z≤d/4:=by simpa only [dist_comm 0 z] using mem_closedBall.mp hz
    have inside:(0:ℂ)∈ball z (d/2):= mem_ball.mpr (by linarith)
    have est:=positive_disk_inner_contact_value (F:=F) (half_pos dp) inside
      (analytic.differentiableOn.mono (sub z hz)) (fun w hw=>by rw [realpart (sub z hz hw)];exact pos w (sub z hz hw))
    rw [realpart (small hz),realpart zero] at est
    have hzpos:0<h z:=pos z (small hz)
    have lower: d/4*h z ≤ (d/2-dist 0 z)*h z:=mul_le_mul_of_nonneg_right (by linarith) hzpos.le
    nlinarith [lower.trans est]
  refine ⟨height,?_⟩
  have grad(z:ℂ)(hz:z∈closedBall 0 (d/4)):‖deriv F z‖≤64*h 0/d:=by
    let G(w:ℂ):=F (w+z)
    have addInside(w:ℂ)(hw:w∈ball (0:ℂ) (d/2)):w+z∈ball z (d/2):=by
      simpa only [mem_ball,dist_eq_norm,add_sub_cancel_right,sub_zero] using hw
    have ag:AnalyticOnNhd ℂ G (ball 0 (d/2)):=by
      intro w hw
      have trans:AnalyticAt ℂ (fun u:ℂ=>u+z) w:=analyticAt_id.add analyticAt_const
      change AnalyticAt ℂ (F ∘ (fun u:ℂ=>u+z)) w
      exact (analytic _ (sub z hz (addInside w hw))).comp (f:=fun u:ℂ=>u+z) (x:=w) trans
    have estimate:=positive_real_part_disk_derivative (f:=G) (half_pos dp) ag
      (by change 0<(F (0+z)).re;rw [zero_add,realpart (small hz)];exact pos _ (small hz))
      (fun w hw=>by change 0≤(F (w+z)).re;rw [realpart (sub z hz (addInside w hw))];exact (pos _ (sub z hz (addInside w hw))).le)
    have derivEq:deriv G 0=deriv F z:=by
      have dl:HasDerivAt F (deriv F z) ((0:ℂ)+z):=by simpa only [zero_add] using (analytic z (small hz)).differentiableAt.hasDerivAt
      have tr:HasDerivAt (fun u:ℂ=>u+z) 1 0 := (hasDerivAt_id (0:ℂ)).add_const z
      change deriv (F ∘ (fun u:ℂ=>u+z)) 0=deriv F z
      simpa only [mul_one] using (dl.comp 0 tr).deriv
    rw [derivEq] at estimate
    have g0:(G 0).re=h z:=by simpa only [G,zero_add] using realpart (small hz)
    rw [g0] at estimate
    apply estimate.trans
    have amount:4*h z/(d/2)=(8*h z)/d:=by ring
    rw [amount]
    exact div_le_div_of_nonneg_right (by linarith [height z hz]) dp.le
  intro u hu v hv
  have estimate:‖F v-F u‖≤(64*h 0/d)*‖v-u‖:=(convex_closedBall (0:ℂ) (d/4)).norm_image_sub_le_of_norm_deriv_le
    (fun z hz=>(analytic z (small hz)).differentiableAt) grad hu hv
  rw [←realpart (small hv),←realpart (small hu),←sub_re,dist_eq_norm]
  exact (abs_re_le_norm _).trans estimate
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.positive_harmonic_disk_quarter_height_chords
