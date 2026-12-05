import TwoAxisHelicoid.MeromorphicHeightPowerCoordinate
import TwoAxisHelicoid.PowerRightHalfPlaneSheets
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Metric Filter Topology Function Complex
open scoped Topology
/-- The reciprocal root used on the right half-plane. Other sheets differ
by a constant root of unity. -/
def physicalReciprocalRoot (n:ℕ)(w:ℂ):ℂ:=exp (-(log w)/(n:ℂ))
theorem physicalReciprocalRoot_ne_zero (n:ℕ)(w:ℂ):physicalReciprocalRoot n w≠0:=exp_ne_zero _
theorem physicalReciprocalRoot_pow {n:ℕ}(hn:0<n){w:ℂ}(nw:w≠0):
    (physicalReciprocalRoot n w)^n=w⁻¹:=by
  have nc:(n:ℂ)≠0:=Nat.cast_ne_zero.mpr hn.ne'
  unfold physicalReciprocalRoot
  rw [←Complex.exp_nat_mul,show (n:ℂ)*(-(log w)/(n:ℂ))= -(log w) by field_simp,Complex.exp_neg,Complex.exp_log nw]
theorem physicalReciprocalRoot_analytic (n:ℕ){w:ℂ}(pos:0<w.re):
    AnalyticAt ℂ (physicalReciprocalRoot n) w:=
  analyticAt_cexp.comp ((analyticAt_clog (Or.inl pos)).neg.div_const)
/-- This includes all unbounded sequences in a closed right half-plane
and is independent of the cut of the principal argument. -/
theorem physicalReciprocalRoot_escapes_to_the_puncture {n:ℕ}(hn:0<n):
    Tendsto (physicalReciprocalRoot n) (cocompact ℂ) (𝓝[≠] (0:ℂ)):=by
  refine tendsto_nhdsWithin_iff.mpr ⟨Metric.tendsto_nhds.mpr ?_,.of_forall (physicalReciprocalRoot_ne_zero n)⟩
  intro δ dp
  have bound:= (isCompact_closedBall (0:ℂ) ((δ^n)⁻¹)).compl_mem_cocompact
  filter_upwards [bound] with w outside
  have big:(δ^n)⁻¹<‖w‖:=lt_of_not_ge (fun le=>outside (mem_closedBall_zero_iff.mpr le))
  have wp:0<‖w‖:=(inv_pos.mpr (pow_pos dp n)).trans big
  have pw:‖physicalReciprocalRoot n w‖^n=‖w‖⁻¹:=by
    rw [←norm_pow,physicalReciprocalRoot_pow hn (norm_pos_iff.mp wp),norm_inv]
  rw [dist_zero_right]
  by_contra! bad
  have low:=pow_le_pow_left₀ dp.le bad n
  rw [pw] at low
  exact (not_le_of_gt ((inv_lt_comm₀ wp (pow_pos dp n)).mpr big)) low
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.physicalReciprocalRoot_analytic
#print axioms TwoAxisHelicoid.Paper.physicalReciprocalRoot_escapes_to_the_puncture
