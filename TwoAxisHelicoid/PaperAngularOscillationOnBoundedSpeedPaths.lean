import TwoAxisHelicoid.PaperUniformIdealOscillationOnCompactRegions
import Mathlib.Topology.UnitInterval
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Metric Filter Topology
open scoped Topology unitInterval NNReal
/-- A material path of bounded physical speed can cross only a bounded
number of fixed physical balls. Its entire ideal-coordinate oscillation
therefore tends to zero under uniform local component control. -/
theorem bounded_speed_paths_have_uniform_small_ideal_oscillation
    {Y:Type*} [TopologicalSpace Y] {ι:Type*} (l:Filter ι) (Z:ι→Y→E3) (d:Y→ℂ)
    {K:Set E3} {δ:ℝ} (dp:0<δ)
    (ctrl:∀ε:ℝ,0<ε→∀ᶠ i in l,∀p:Y,Z i p∈K→
      ∀q∈connectedComponentIn ((Z i) ⁻¹' ball (Z i p) δ) p,dist (d q) (d p)<ε)
    (B:ℝ≥0) {ε:ℝ} (ep:0<ε):∀ᶠ i in l,∀γ:C(unitInterval,Y),
      LipschitzWith B ((Z i) ∘ γ) → (∀t,Z i (γ t)∈K) → ∀t,dist (d (γ t)) (d (γ 0))<ε:=by
  obtain ⟨N,hn⟩:=exists_nat_gt (max 1 ((B:ℝ)/δ))
  have np:0<(N:ℝ):=lt_trans zero_lt_one ((le_max_left _ _).trans_lt hn)
  have small:(B:ℝ)/(N:ℝ)<δ:=(div_lt_iff₀ np).mpr (by linarith only [(div_lt_iff₀ dp).mp ((le_max_right _ _).trans_lt hn)])
  let η:=ε/(2*(N:ℝ))
  have ηp:0<η:=div_pos ep (by positivity)
  filter_upwards [ctrl η ηp] with i localbound
  intro γ lip inK t
  let realTime(k:ℕ):ℝ:=(min (k:ℝ) (N:ℝ)/(N:ℝ))*(t:ℝ)
  have lo(k:ℕ):0≤ min (k:ℝ) (N:ℝ)/(N:ℝ):=div_nonneg (le_min (Nat.cast_nonneg _) np.le) np.le
  have hi(k:ℕ):min (k:ℝ) (N:ℝ)/(N:ℝ)≤1:=(div_le_one np).mpr (min_le_right _ _)
  let τ(k:ℕ):unitInterval:=⟨realTime k,mul_nonneg (lo k) t.2.1,((mul_le_mul_of_nonneg_right (hi k) t.2.1).trans (by simpa using t.2.2))⟩
  have tf(k:ℕ)(kN:k≤N):(τ k:ℝ)=(k:ℝ)/(N:ℝ)*(t:ℝ):=by
    simp only [τ,realTime,min_eq_left (Nat.cast_le.mpr kN)]
  have start:τ 0=0:=Subtype.ext (by simp [tf 0 (Nat.zero_le _)])
  have en:τ N=t:=Subtype.ext (by simp [tf N le_rfl,np.ne'])
  have step(k:ℕ)(kN:k<N):dist (d (γ (τ (k+1)))) (d (γ (τ k)))<η:=by
    have k1:k+1≤N:=by omega
    have gap:(τ (k+1):ℝ)=(τ k:ℝ)+(t:ℝ)/(N:ℝ):=by rw [tf _ k1,tf _ kN.le,Nat.cast_succ];ring
    have mono:τ k≤τ (k+1):=by change _≤(τ (k+1):ℝ);rw [gap];linarith [div_nonneg t.2.1 np.le]
    have fit:γ '' Icc (τ k) (τ (k+1))⊆(Z i) ⁻¹' ball (Z i (γ (τ k))) δ:=by
      rintro _ ⟨s,hs,rfl⟩
      have b:=lip.dist_le_mul s (τ k)
      change dist (Z i (γ s)) (Z i (γ (τ k)))≤(B:ℝ)*dist (s:ℝ) (τ k:ℝ) at b
      rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (show (τ k:ℝ)≤(s:ℝ) from hs.1))] at b
      have upper:(s:ℝ)≤(τ (k+1):ℝ):=hs.2
      rw [gap] at upper
      have sc:(s:ℝ)-(τ k:ℝ)≤1/(N:ℝ):=by linarith [div_le_div_of_nonneg_right t.2.2 np.le]
      exact mem_ball.mpr (b.trans_lt ((mul_le_mul_of_nonneg_left sc B.coe_nonneg).trans_lt
        (by simpa only [mul_one_div] using small)))
    have pin:γ (τ k)∈γ '' Icc (τ k) (τ (k+1)):=mem_image_of_mem _ ⟨le_rfl,mono⟩
    have qin:γ (τ (k+1))∈γ '' Icc (τ k) (τ (k+1)):=mem_image_of_mem _ ⟨mono,le_rfl⟩
    exact localbound (γ (τ k)) (inK _) _ ((isPreconnected_Icc.image _ γ.continuous.continuousOn).subset_connectedComponentIn pin fit qin)
  have bd(k:ℕ)(kN:k≤N):dist (d (γ (τ k))) (d (γ 0))≤(k:ℝ)*η:=by
    induction k with
    | zero=>simp [start]
    | succ k ih=>
      have prev:=ih (by omega)
      have next:=step k (by omega)
      rw [Nat.cast_succ]
      linarith [dist_triangle (d (γ (τ (k+1)))) (d (γ (τ k))) (d (γ 0))]
  have eq:(N:ℝ)*η=ε/2:=by dsimp [η];field_simp
  exact (en ▸ (bd N le_rfl)).trans_lt (eq ▸ half_lt_self ep)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.bounded_speed_paths_have_uniform_small_ideal_oscillation
