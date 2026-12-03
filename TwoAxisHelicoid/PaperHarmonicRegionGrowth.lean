import TwoAxisHelicoid.PaperPositiveDiskBoundary
import TwoAxisHelicoid.RealCoefficientSymmetry
import TwoAxisHelicoid.HarmonicComplexCoefficient
import Mathlib.Analysis.Complex.Harmonic.MeanValue

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric Topology InnerProductSpace
open scoped Topology

/-- The complex derivative of any local holomorphic conjugate of a scalar
harmonic function depends only on its real part. -/
theorem holomorphic_derivative_from_real_germ {u : ℂ → ℝ} {F : ℂ → ℂ} {z : ℂ}
    (d : DifferentiableAt ℂ F z) (e : (fun w => (F w).re) =ᶠ[𝓝 z] u) :
    deriv F z = scalarComplexCoefficient u z := by
  have h : HasFDerivAt u (realCoefficientDerivative (deriv F z)) z :=
    (Complex.reCLM.hasFDerivAt.comp z (d.hasDerivAt.hasFDerivAt.restrictScalars ℝ)).congr_of_eventuallyEq e.symm
  exact realCoefficientDerivative_injective (h.unique (scalarComplexCoefficient_hasFDerivAt h.differentiableAt))

/-- A bound on the boundary gradient of a positive harmonic function controls
its value throughout the region. This holds in multiply connected domains. -/
theorem positive_harmonic_region_growth {u : ℂ → ℝ} {U : Set ℂ}
    (op : IsOpen U) (har : HarmonicOnNhd u (closure U)) (pos : ∀ p∈U, 0<u p) {C : ℝ}
    (level : ∀ q∈frontier U, u q=0 ∧ ‖scalarComplexCoefficient u q‖≤C)
    {a : ℂ} (out : a∉U) (p : ℂ) (inside : p∈U) :
    u p ≤ 2 * dist p a * C := by
  let R := infDist p Uᶜ
  have ne : Uᶜ.Nonempty := ⟨a,out⟩
  have rp : 0<R := (infDist_pos_iff_notMem_closure ne).mp (by rw [op.isClosed_compl.closure_eq]; exact not_not.mpr inside)
  obtain ⟨q,qout,qd⟩ := op.isClosed_compl.exists_infDist_eq_dist ne p
  have rad : dist q p=R := (dist_comm q p).trans qd.symm
  have cover : ball p R ⊆ U := ball_infDist_compl_subset
  have cb : closedBall p R ⊆ closure U := by rw [← closure_ball _ rp.ne']; exact closure_mono cover
  have cq : q∈closedBall p R := mem_closedBall.mpr rad.le
  have fr : q∈frontier U := by rw [frontier,op.interior_eq]; exact ⟨cb cq,qout⟩
  obtain ⟨zero,bq⟩ := level q fr
  obtain ⟨ε,ep,sub⟩ := (isCompact_closedBall p R).exists_thickening_subset_open
    (isOpen_setOfPred_harmonicAt u) (fun w hw => har w (cb hw))
  rw [thickening_closedBall ep rp.le] at sub
  obtain ⟨F,ha,eq⟩ := HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq sub
  have incl : closedBall p R ⊆ ball p (ε+R) := closedBall_subset_ball (lt_add_of_pos_left R ep)
  have hq := incl cq
  have all := ball_subset_closedBall.trans incl
  have eqn : (fun w => (F w).re) =ᶠ[𝓝 q] u := by
    filter_upwards [isOpen_ball.mem_nhds hq] with w hw using eq hw
  have d := (ha q hq).differentiableAt
  have low := positive_disk_boundary_gradient rp rad
    (fun z hz => (ha z (all hz)).differentiableWithinAt)
    (fun z hz => (pos z (cover hz)).trans_eq (show (F z).re=u z from eq (all hz)).symm)
    ((eq hq).trans zero) d
  rw [show (F p).re=u p from eq (all (mem_ball_self rp)),holomorphic_derivative_from_real_germ d eqn] at low
  have bound : R ≤ dist p a := infDist_le_dist_of_mem out
  exact low.trans (mul_le_mul (mul_le_mul_of_nonneg_left bound (by norm_num)) bq (norm_nonneg _) (by positivity))

end TwoAxisHelicoid.Paper
