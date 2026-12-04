import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric Topology Bornology Asymptotics
open scoped Topology

private theorem right_halfplane_bounded_max {f : ℂ→ℂ} (hd : DiffContOnCl ℂ f {z : ℂ | 0<z.re})
    {M C : ℝ} (bound : ∀ z : ℂ,0≤z.re → ‖f z‖≤M) (edge : ∀ t : ℝ,‖f (t*I)‖≤C)
    {z : ℂ} (hp : 0≤z.re) : ‖f z‖≤C := by
  apply PhragmenLindelof.right_half_plane_of_bounded_on_real hd _ _ edge hp
  · refine ⟨0,by norm_num,0,Asymptotics.IsBigO.of_bound M ?_⟩
    apply eventually_inf_principal.mpr
    filter_upwards with z hz
    simpa using bound z (show 0<z.re from hz).le
  · refine ⟨M,?_⟩
    change ∀ᶠ x : ℝ in atTop, ‖f x‖≤M
    filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    exact bound _ hx

private theorem right_plane_kernel {A : ℝ} (pa : 0<A) {z : ℂ} (hp : 0≤z.re) :
    A ≤ ‖z+(A:ℂ)‖ ∧ ‖z‖ ≤ ‖z+(A:ℂ)‖ := by
  have h := Complex.re_le_norm (z+(A:ℂ))
  rw [add_re,ofReal_re] at h
  have squares : ‖z‖^2 ≤ ‖z+(A:ℂ)‖^2 := by
    rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]
    simp only [add_re,add_im,ofReal_re,ofReal_im,add_zero]
    nlinarith [mul_nonneg hp pa.le]
  exact ⟨by linarith, (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp squares⟩

/-- A bounded holomorphic function on a half-plane that is continuous on
the finite boundary and tends to zero along both ends of that boundary
tends to zero at infinity uniformly over the whole closed half-plane. -/
theorem closed_right_halfplane_boundary_decay {f : ℂ→ℂ}
    (hd : DiffContOnCl ℂ f {z : ℂ | 0<z.re}) {M : ℝ}
    (bound : ∀ z : ℂ, 0≤z.re → ‖f z‖≤M)
    (edge : ∀ ε : ℝ,0<ε → ∃ T : ℝ, ∀ t : ℝ, T≤|t| → ‖f (t*I)‖≤ε) :
    ∀ ε : ℝ, 0<ε → ∃ R : ℝ, ∀ z : ℂ, 0≤z.re → R≤‖z‖ → ‖f z‖≤ε := by
  intro ε ep
  obtain ⟨T,hT⟩ := edge (ε/2) (half_pos ep)
  let A := max 1 (2*(max M 0)*(max T 0)/ε)
  have pa : 0<A := zero_lt_one.trans_le (le_max_left _ _)
  have prod : M * T ≤ (ε/2)*A := by
    have lower := le_max_right 1 (2*(max M 0)*(max T 0)/ε)
    have h := (div_le_iff₀ ep).mp lower
    have hm : 0≤M := (norm_nonneg (f 0)).trans (bound 0 (by simp))
    have b : M*T ≤ max M 0 * max T 0 := by rw [max_eq_left hm]; exact mul_le_mul_of_nonneg_left (le_max_left _ _) hm
    change M*T≤(ε/2)*max 1 (2*(max M 0)*(max T 0)/ε)
    nlinarith
  let g (z : ℂ) := f z*(z/(z+(A:ℂ)))
  have onClosed : closure {z : ℂ | 0<z.re} ⊆ {z : ℂ | 0≤z.re} :=
    closure_minimal (fun z hz=>(show 0<z.re from hz).le) (isClosed_le continuous_const continuous_re)
  have den {z : ℂ} (hp : 0≤z.re) : z+(A:ℂ)≠0 := by
    intro e
    have d := (right_plane_kernel pa hp).1
    rw [e,norm_zero] at d
    linarith
  have analytic : DiffContOnCl ℂ g {z : ℂ | 0<z.re} := by
    refine ⟨fun z hz => (hd.differentiableOn z hz).mul ((differentiableWithinAt_id).div
      (differentiableWithinAt_id.add_const _) (den hz.le)),?_⟩
    exact hd.continuousOn.mul (continuousOn_id.div (continuousOn_id.add continuousOn_const)
      (fun z hz => den (onClosed hz)))
  have bd (z : ℂ) (hp : 0≤z.re) : ‖g z‖≤‖f z‖ := by
    rw [show ‖g z‖=‖f z‖*(‖z‖/‖z+(A:ℂ)‖) by simp [g]]
    exact mul_le_of_le_one_right (norm_nonneg _) ((div_le_one (norm_pos_iff.mpr (den hp))).mpr (right_plane_kernel pa hp).2)
  have side (t : ℝ) : ‖g (t*I)‖≤ε/2 := by
    have hp : 0≤((t:ℂ)*I).re := by simp
    by_cases h : T≤|t|
    · exact (bd _ hp).trans (hT t h)
    · have small : |t|≤T := le_of_lt (lt_of_not_ge h)
      have denA := (right_plane_kernel pa hp).1
      rw [show ‖g ((t:ℂ)*I)‖=‖f ((t:ℂ)*I)‖*|t|/‖(t:ℂ)*I+(A:ℂ)‖ by simp [g,div_eq_mul_inv,mul_assoc]]
      apply (div_le_iff₀ (norm_pos_iff.mpr (den hp))).mpr
      exact ((mul_le_mul (bound _ hp) small (abs_nonneg _) ((norm_nonneg _).trans (bound _ hp))).trans prod).trans
        (mul_le_mul_of_nonneg_left denA (half_pos ep).le)
  refine ⟨A,?_⟩
  intro z hp big
  have h := right_halfplane_bounded_max analytic (M:=M) (fun u h => (bd u h).trans (bound u h)) side hp
  have n : ‖g z‖=‖f z‖*‖z‖/‖z+(A:ℂ)‖ := by simp [g,div_eq_mul_inv,mul_assoc]
  rw [n] at h
  have a := (div_le_iff₀ (norm_pos_iff.mpr (den hp))).mp h
  have b : ‖z+(A:ℂ)‖≤2*‖z‖ := by
    have triangle := norm_add_le z (A:ℂ)
    rw [norm_real,Real.norm_eq_abs,abs_of_pos pa] at triangle
    linarith
  have hpos := pa.trans_le big
  apply (le_of_mul_le_mul_right _ hpos)
  nlinarith [mul_le_mul_of_nonneg_left b (half_pos ep).le]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.closed_right_halfplane_boundary_decay