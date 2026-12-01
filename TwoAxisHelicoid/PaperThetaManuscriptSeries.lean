import TwoAxisHelicoid.SigmaAllIdentities
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! The literal floor-sign theta series in 11.1, its absolute and locally
uniform convergence, and all termwise derivatives. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology
open scoped Topology
set_option maxHeartbeats 1400000

theorem thetaSign_eq_floor_power (n : ℕ) : thetaSign n=(-1:ℂ)^(n/2) := by
  rw [neg_one_pow_eq_pow_mod_two]
  unfold thetaSign
  split_ifs with h
  · have he : (n/2)%2=0 := by omega
    simp [he]
  · have he : (n/2)%2=1 := by omega
    simp [he]

def paperThetaSeries (t : ℝ) (v : ℂ) : ℂ :=
  ∑' n : ℕ,(-1:ℂ)^(n/2)*(Real.exp (-Real.pi*t*n*(n+1)/2):ℂ)*sin ((2*n+1:ℂ)*v)

theorem paperThetaSeries_eq_thetaJet (t : ℝ) : paperThetaSeries t=thetaJet t 0 := by
  funext v
  apply tsum_congr
  intro n
  simp only [thetaTerm,thetaSign_eq_floor_power,pow_zero,mul_one,sineJet_zero]

theorem thetaTerm_absolute_summable {t : ℝ} (ht : 0<t) (j : ℕ) (v : ℂ) :
    Summable (fun n => ‖thetaTerm t j n v‖) :=
  (thetaMajorant_summable ht |v.im| j).of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun n => thetaTerm_norm_le le_rfl le_rfl j n)

theorem thetaJet_uniform_on_strips {t : ℝ} (ht : 0<t) (j : ℕ) (y : ℝ) :
    TendstoUniformlyOn (fun N v => ∑ n∈Finset.range N,thetaTerm t j n v)
      (thetaJet t j) atTop {v : ℂ | |v.im|≤y} :=
  tendstoUniformlyOn_tsum_nat (thetaMajorant_summable ht y j)
    (fun n _v hv => thetaTerm_norm_le le_rfl hv j n)

theorem thetaJet_locally_uniform {t : ℝ} (ht : 0<t) (j : ℕ) :
    TendstoLocallyUniformly (fun N v => ∑ n∈Finset.range N,thetaTerm t j n v)
      (thetaJet t j) atTop := by
  apply tendstoLocallyUniformly_iff_forall_isCompact.mpr
  intro K hK
  rcases K.eq_empty_or_nonempty with rfl | hn
  · exact tendstoUniformlyOn_empty
  obtain ⟨v,hv,_,hbound⟩ := hK.exists_sSup_image_eq_and_ge hn
    (show ContinuousOn (fun w : ℂ => |w.im|) K by fun_prop)
  exact (thetaJet_uniform_on_strips ht j |v.im|).mono (fun w hw => hbound w hw)

theorem paperThetaSeries_iteratedDeriv {t : ℝ} (ht : 0<t) (j : ℕ) :
    iteratedDeriv j (paperThetaSeries t)=thetaJet t j := by
  rw [paperThetaSeries_eq_thetaJet,thetaJet_iteratedDeriv ht]

theorem paperThetaSeries_analytic {t : ℝ} (ht : 0<t) :
    AnalyticOnNhd ℂ (paperThetaSeries t) univ := by
  rw [paperThetaSeries_eq_thetaJet]
  intro v _
  exact (show Differentiable ℂ (thetaJet t 0) from
    fun w => (thetaJet_hasDerivAt ht 0 w).differentiableAt).analyticAt v

theorem paperThetaSeries_derivative_nonzero {t : ℝ} (ht : 0<t) :
    deriv (paperThetaSeries t) 0≠0 := by
  rw [paperThetaSeries_eq_thetaJet,(thetaJet_hasDerivAt ht 0 0).deriv]
  intro hz
  have h := thetaScaledJet_one_ne_zero_of_pos ht
  apply h
  simp [thetaScaledJet,hz]

theorem paperThetaSeries_regular_nonzero {t : ℝ} (ht : 0<t) {z : ℂ}
    (hz : z∉(rhombicPeriodPair t ht).lattice) : paperThetaSeries t (Real.pi*z/2)≠0 := by
  rw [paperThetaSeries_eq_thetaJet]
  exact mt (thetaJet_zero_iff_rhombic_lattice_of_pos ht z).mp hz

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.thetaSign_eq_floor_power
#print axioms TwoAxisHelicoid.Paper.thetaJet_locally_uniform
#print axioms TwoAxisHelicoid.Paper.paperThetaSeries_iteratedDeriv
#print axioms TwoAxisHelicoid.Paper.paperThetaSeries_derivative_nonzero
#print axioms TwoAxisHelicoid.Paper.paperThetaSeries_regular_nonzero
