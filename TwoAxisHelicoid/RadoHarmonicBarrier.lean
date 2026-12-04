import TwoAxisHelicoid.PoissonDiskBoundary
import TwoAxisHelicoid.BoundedHarmonicStripMinimum
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.Harmonic.Analytic
namespace TwoAxisHelicoid.Paper
open Set Complex Filter Metric Topology InnerProductSpace Bornology
open scoped Topology ContDiff
noncomputable section

/-- A logarithmic barrier removes the zero set of a continuous scalar
weight from the maximum principle. On its nonzero locus log|f| and H
are harmonic. No smoothness or measure bound on the zero set is used. -/
theorem rado_logarithmic_comparison (f : ℂ → ℂ) (H : ℂ → ℝ) (c : ℂ) (r : ℝ)
    (_rp : 0<r) (cf : ContinuousOn f (closedBall c r)) (ch : ContinuousOn H (closedBall c r))
    (logH : ∀ z∈ball c r, f z≠0 → HarmonicAt (fun w => Real.log ‖f w‖) z)
    (hh : ∀ z∈ball c r, f z≠0 → HarmonicAt H z)
    (edge : ∀ z∈sphere c r, H z≤0) : ∀ z∈ball c r, f z≠0 → H z≤0 := by
  let U := {x | x∈ball c r ∧ f x≠0}
  have sub : U⊆closedBall c r := fun x hx => ball_subset_closedBall hx.1
  have clsub : closure U⊆closedBall c r := closure_minimal sub isClosed_closedBall
  have op : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have cf' := cf.continuousAt (mem_of_superset (isOpen_ball.mem_nhds hx.1) ball_subset_closedBall)
    exact inter_mem (isOpen_ball.mem_nhds hx.1) (cf'.preimage_mem_nhds (isOpen_ne.mem_nhds hx.2))
  have bd : IsBounded U := isBounded_closedBall.subset sub
  obtain ⟨Cm,hCm⟩ := (isCompact_closedBall c r).bddAbove_image cf.norm
  obtain ⟨B,hB⟩ := (isCompact_closedBall c r).bddAbove_image ch
  let M := max 1 Cm
  have mp : 0<M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have norm (z : ℂ) (hz : z∈U) : ‖f z‖≤M :=
    (hCm (mem_image_of_mem (fun w => ‖f w‖) (sub hz))).trans (le_max_right _ _)
  have hBound (z : ℂ) (hz : z∈U) : H z≤B := hB (mem_image_of_mem H (sub hz))
  have test (t : ℝ) (tp : 0<t) :
      ∀ z∈U, 0≤t*(Real.log M-Real.log ‖f z‖)-H z := by
    let V := fun z => t*(Real.log M-Real.log ‖f z‖)-H z
    apply bounded_domain_harmonic_nonneg op bd (u:=V)
    · intro z hz
      exact (((harmonicAt_const (c:=Real.log M)).sub (logH z hz.1 hz.2)).const_smul (c:=t)).sub (hh z hz.1 hz.2)
    · intro z hz e ep
      have zcl := clsub hz.1
      have fnear : ContinuousWithinAt f U z := (cf z zcl).mono sub
      have hnear : ContinuousWithinAt H U z := (ch z zcl).mono sub
      by_cases zero : f z=0
      · let d := Real.exp (Real.log M-(B+1)/t)
        have too := fnear.norm.tendsto.eventually_lt_const
          (show ‖f z‖<d from by rw [zero,norm_zero];exact Real.exp_pos _)
        filter_upwards [self_mem_nhdsWithin,too] with w wU small
        have log := Real.log_lt_log (norm_pos_iff.mpr wU.2) small
        rw [show Real.log d=Real.log M-(B+1)/t from Real.log_exp _] at log
        have low : (B+1)/t < Real.log M-Real.log ‖f w‖ := by linarith
        have g := (div_lt_iff₀ tp).mp low
        dsimp only [V]
        nlinarith [hBound w wU]
      · have circ : z∈sphere c r := by
          apply mem_sphere.mpr
          apply le_antisymm (mem_closedBall.mp zcl)
          apply le_of_not_gt
          intro inside
          exact hz.2 (mem_interior_iff_mem_nhds.mpr (op.mem_nhds ⟨mem_ball.mpr inside,zero⟩))
        have small := hnear.tendsto.eventually_lt_const ((edge z circ).trans_lt ep)
        filter_upwards [self_mem_nhdsWithin,small] with w wU wh
        have nonneg := mul_nonneg tp.le (sub_nonneg.mpr (Real.log_le_log (norm_pos_iff.mpr wU.2) (norm w wU)))
        dsimp only [V];linarith
  intro z hz nz
  by_contra! pos
  let d := Real.log M-Real.log ‖f z‖
  let t := H z/(2*(|d|+1))
  have tp : 0<t := div_pos pos (by positivity)
  have cut := test t tp z ⟨hz,nz⟩
  have one : t*(2*(|d|+1))=H z := div_mul_cancel₀ _ (by positivity)
  have ord := mul_le_mul_of_nonneg_left (le_abs_self d) tp.le
  change 0≤t*d-H z at cut
  nlinarith

/-- For a continuous f holomorphic off its zeros, the Dirichlet
solutions for either real component agree with the prescribed
component at every nonzero interior point. -/
theorem rado_harmonic_replacement (f : ℂ → ℂ) (v : ℂ → ℝ) (c : ℂ) (r : ℝ)
    (rp : 0<r) (cf : ContinuousOn f (closedBall c r)) (cv : ContinuousOn v (closedBall c r))
    (hol : ∀ z∈ball c r,f z≠0 → AnalyticAt ℂ f z)
    (vh : ∀ z∈ball c r,f z≠0 → HarmonicAt v z) :
    ∃ H : ℂ → ℝ, HarmonicOnNhd H (ball c r) ∧ ∀ z∈ball c r, f z≠0 → H z=v z := by
  obtain ⟨H,Hh,Hc,bdy⟩ := continuous_disk_dirichlet_solution rp (cv.mono sphere_subset_closedBall)
  have logH (z : ℂ) (hz : z∈ball c r) (nz : f z≠0) := (hol z hz nz).harmonicAt_log_norm nz
  have upper := rado_logarithmic_comparison f (fun z => H z-v z) c r rp cf (Hc.sub cv) logH
    (fun z hz nz => (Hh z hz).sub (vh z hz nz)) (fun z hz => sub_nonpos.mpr (bdy hz).le)
  have lower := rado_logarithmic_comparison f (fun z => v z-H z) c r rp cf (cv.sub Hc) logH
    (fun z hz nz => (vh z hz nz).sub (Hh z hz)) (fun z hz => sub_nonpos.mpr (bdy hz).symm.le)
  exact ⟨H,Hh,fun z hz nz => le_antisymm (sub_nonpos.mp (upper z hz nz)) (sub_nonpos.mp (lower z hz nz))⟩

end
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.rado_logarithmic_comparison
#print axioms TwoAxisHelicoid.Paper.rado_harmonic_replacement
