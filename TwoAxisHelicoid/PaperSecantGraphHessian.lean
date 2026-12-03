import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology MeasureTheory
open scoped Topology ContDiff Interval

variable {J:Type*} [NormedAddCommGroup J] [NormedSpace ℝ J]

def graphJetSegment (p q:J) (t:ℝ):J:=p+t • (q-p)

def secantGraphHessian (A:J→ℝ) (p q:J):J→L[ℝ]J→L[ℝ]ℝ:=
  ∫ t in (0:ℝ)..1,fderiv ℝ (fderiv ℝ A) (graphJetSegment p q t)

theorem graphJetSegment_hasDerivAt (p q:J) (t:ℝ):
    HasDerivAt (graphJetSegment p q) (q-p) t := by
  change HasDerivAt (fun u:ℝ=>p+u • (q-p)) (q-p) t
  simpa only [id_eq,one_smul] using ((hasDerivAt_id t).smul_const (q-p)).const_add p

private theorem hessian_on_segment {A:J→ℝ} {p q:J}
    (smooth:∀ t∈Icc (0:ℝ) 1,ContDiffAt ℝ ∞ A (graphJetSegment p q t)) :
    ContinuousOn (fun t=>fderiv ℝ (fderiv ℝ A) (graphJetSegment p q t)) (Icc (0:ℝ) 1) := by
  intro t ht
  have grad:ContDiffAt ℝ ∞ (fderiv ℝ A) (graphJetSegment p q t):=(smooth t ht).fderiv_right (by simp)
  exact ((grad.continuousAt_fderiv (by simp)).comp (graphJetSegment_hasDerivAt p q t).continuousAt).continuousWithinAt

/-- Exact fundamental theorem of calculus for the two first variations.
Only the straight segment between the two physical jets must be regular. -/
theorem secant_graph_first_variation {A:J→ℝ} {p q:J}
    (smooth:∀ t∈Icc (0:ℝ) 1,ContDiffAt ℝ ∞ A (graphJetSegment p q t)) :
    secantGraphHessian A p q (q-p)=fderiv ℝ A q-fderiv ℝ A p := by
  have cont:=hessian_on_segment smooth
  rw [secantGraphHessian,ContinuousLinearMap.intervalIntegral_apply (cont.intervalIntegrable_of_Icc zero_le_one (μ:=volume))]
  have derivative (t:ℝ) (ht:t∈uIcc (0:ℝ) 1):
      HasDerivAt (fun u=>fderiv ℝ A (graphJetSegment p q u))
        (fderiv ℝ (fderiv ℝ A) (graphJetSegment p q t) (q-p)) t := by
    have st:=smooth t (uIcc_of_le (show (0:ℝ)≤1 by norm_num) ▸ ht)
    have g:ContDiffAt ℝ ∞ (fderiv ℝ A) (graphJetSegment p q t):=st.fderiv_right (by simp)
    exact (g.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (graphJetSegment_hasDerivAt p q t)
  have ev:ContinuousOn (fun t=>fderiv ℝ (fderiv ℝ A) (graphJetSegment p q t) (q-p)) (Icc (0:ℝ) 1):=
    cont.clm_apply continuousOn_const
  simpa [graphJetSegment] using intervalIntegral.integral_eq_sub_of_hasDerivAt derivative
    (ev.intervalIntegrable_of_Icc zero_le_one (μ:=volume))

theorem secant_graph_hessian_apply {A:J→ℝ} {p q:J}
    (smooth:∀ t∈Icc (0:ℝ) 1,ContDiffAt ℝ ∞ A (graphJetSegment p q t)) (v w:J) :
    secantGraphHessian A p q v w =
      ∫ t in (0:ℝ)..1,fderiv ℝ (fderiv ℝ A) (graphJetSegment p q t) v w := by
  have cont:=hessian_on_segment smooth
  rw [secantGraphHessian,ContinuousLinearMap.intervalIntegral_apply (cont.intervalIntegrable_of_Icc zero_le_one (μ:=volume)),
    ContinuousLinearMap.intervalIntegral_apply ((cont.clm_apply (continuousOn_const (c:=v))).intervalIntegrable_of_Icc zero_le_one (μ:=volume))]

theorem secant_graph_hessian_symmetric {A:J→ℝ} {p q:J}
    (smooth:∀ t∈Icc (0:ℝ) 1,ContDiffAt ℝ ∞ A (graphJetSegment p q t)) (v w:J) :
    secantGraphHessian A p q v w=secantGraphHessian A p q w v := by
  rw [secant_graph_hessian_apply smooth,secant_graph_hessian_apply smooth]
  apply intervalIntegral.integral_congr
  intro t ht
  exact (smooth t (uIcc_of_le (show (0:ℝ)≤1 by norm_num) ▸ ht)).isSymmSndFDerivAt (by simp) v w

end TwoAxisHelicoid.Paper
