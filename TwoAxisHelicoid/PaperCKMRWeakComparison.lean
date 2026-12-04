import TwoAxisHelicoid.PaperCKMRCompactCoreComparison
import TwoAxisHelicoid.AnalyticPlaneLaplacian

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Complex Metric Topology InnerProductSpace Bornology Laplacian
open scoped Topology ContDiff

private theorem real_square_laplacian (z : ℂ) : (Δ (fun z : ℂ => z.re*z.re)) z=2 := by
  have ar : AnalyticAt ℝ Complex.re z := reCLM.analyticAt z
  have hr : HarmonicAt Complex.re z := analyticAt_id.harmonicAt_re
  have dre : fderiv ℝ Complex.re z=reCLM := reCLM.hasFDerivAt.fderiv
  rw [laplacian_mul_plane ar ar,hr.2.self_of_nhds]
  norm_num [planePartial,dre]

/-- Weak comparison with a compact exceptional core, including tests that
are harmonic or have a vanishing Laplacian at a critical point. -/
theorem bounded_chart_weak_exhaustion_comparison {U K : Set ℂ} (op : IsOpen U)
    (bounded : IsBounded U) (core : IsCompact K) {f F : ℂ → ℝ}
    (fc : ContinuousOn f K) (edgeK : ∀ z∈K, z∉U → 0≤f z)
    (fs : ∀ z∈U, AnalyticAt ℝ f z ∧ (Δ f) z≤0)
    (lower : ∃ B : ℝ, ∀ z∈U, B≤f z)
    (exhaust : ∀ z∈U, z∉K → 0≤F z ∧ AnalyticAt ℝ F z ∧ (Δ F) z≤0)
    (edge : ∀ z∈frontier U,
      (∀ ε>0, ∀ᶠ w in 𝓝[U] z, -ε≤f w) ∨ Tendsto F (𝓝[U] z) atTop) :
    ∀ z∈U, 0≤f z := by
  obtain ⟨R,bound⟩ := isBounded_iff_forall_norm_le.mp (bounded.union core.isBounded)
  let g := (fun _ : ℂ => R^2) - (fun w : ℂ => w.re*w.re)
  have pos (z : ℂ) (hz : z∈U∪K) : 0≤g z := by
    have h := (Complex.abs_re_le_norm z).trans (bound z hz)
    have v := sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2
    change 0≤R^2-z.re*z.re
    nlinarith
  have reA (z : ℂ) : AnalyticAt ℝ (fun w : ℂ => w.re*w.re) z :=
    (reCLM.analyticAt z).mul (reCLM.analyticAt z)
  have ag (z : ℂ) : AnalyticAt ℝ g z := analyticAt_const.sub (reA z)
  have glap (z : ℂ) : (Δ g) z= -2 := by
    have c : ContDiffAt ℝ 2 (fun _ : ℂ => R^2) z := contDiffAt_const
    have r : ContDiffAt ℝ 2 (fun w : ℂ => w.re*w.re) z := (reA z).contDiffAt
    dsimp only [g]
    rw [c.laplacian_sub r,real_square_laplacian,laplacian_const]
    simp
  have compare (t : ℝ) (tp : 0<t) : ∀ z∈U, 0≤f z+t*g z := by
    let k := f+t • g
    apply bounded_chart_exhaustion_comparison (f:=k) (F:=F) op bounded core
    · exact fc.add (continuous_const.mul (continuous_iff_continuousAt.mpr fun z => (ag z).continuousAt)).continuousOn
    · intro z zk no
      exact add_nonneg (edgeK z zk no) (mul_nonneg tp.le (pos z (Or.inr zk)))
    · intro z zu
      have a : ContDiffAt ℝ 2 f z := (fs z zu).1.contDiffAt
      have b : ContDiffAt ℝ 2 g z := (ag z).contDiffAt
      have c : ContDiffAt ℝ 2 (t • g) z := b.const_smul t
      refine ⟨(fs z zu).1.add (analyticAt_const.mul (ag z)),?_⟩
      dsimp only [k]
      rw [a.laplacian_add c,laplacian_smul t b,glap,smul_eq_mul]
      linarith [(fs z zu).2]
    · obtain ⟨B,lb⟩ := lower
      exact ⟨B,fun z zu => (lb z zu).trans (le_add_of_nonneg_right (mul_nonneg tp.le (pos z (Or.inl zu))))⟩
    · exact exhaust
    · intro z bz
      rcases edge z bz with e | inf
      · left
        intro ε ep
        filter_upwards [e ε ep,self_mem_nhdsWithin] with x hx xu
        exact hx.trans (le_add_of_nonneg_right (mul_nonneg tp.le (pos x (Or.inl xu))))
      · exact Or.inr inf
  intro z zu
  by_contra! neg
  let t := -f z/(2*(g z+1))
  have gp := pos z (Or.inl zu)
  have den : 0<2*(g z+1) := by linarith
  have tp : 0<t := div_pos (neg_pos.mpr neg) den
  have eq : t*(2*(g z+1))= -f z := div_mul_cancel₀ _ den.ne'
  nlinarith [compare t tp z zu,mul_nonneg tp.le gp]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.bounded_chart_weak_exhaustion_comparison
