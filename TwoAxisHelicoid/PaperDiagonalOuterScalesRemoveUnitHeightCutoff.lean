import TwoAxisHelicoid.PaperGrowingBallsQuantifySignedMaterialWindows
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric
open scoped RealInnerProductSpace
/-- Diagonal outer rescaling of genuine surfaces, using only estimates on
fixed compact balls of the preceding scales. The height cutoff and permitted
wrong sign both vanish along the new sequence. -/
theorem material_sign_tests_on_unit_barriers_have_uniform_outer_rescalings
    {Q:Type*}(X:Q→E3)(G:Q→ℝ)(m:E3)(l:Ultrafilter ℕ)(finer:(l:Filter ℕ)≤atTop)
    (a:ℕ→ℝ)(ap:∀i,0<a i)(sh:Tendsto a atTop (𝓝 0))
    (test:∀B ε:ℝ,0<ε→∀ᶠ i in (l:Filter ℕ),∀q:Q,‖a i • X q‖≤B →
      (1≤ inner ℝ (a i • X q) m → -ε<G q) ∧
      (inner ℝ (a i • X q) m≤ -1 → G q<ε)):
    ∃b:ℕ→ℝ,(∀n,0<b n) ∧ Tendsto b atTop (𝓝 0) ∧
      ∀n:ℕ,∀q:Q,‖b n • X q‖≤(n:ℝ)+1 →
        (1/((n:ℝ)+1)≤ inner ℝ (b n • X q) m → -(1/((n:ℝ)+1))<G q) ∧
        (inner ℝ (b n • X q) m≤ -(1/((n:ℝ)+1)) → G q<1/((n:ℝ)+1)):=by
  let D:ℕ→ℝ:=fun n=>(n:ℝ)+1
  have dp(n:ℕ):0<D n:=by dsimp [D];positivity
  have choose(n:ℕ):∃i:ℕ,a i<1 ∧ ∀q:Q,‖a i • X q‖≤(D n)^2 →
      (1≤ inner ℝ (a i • X q) m → -(1/D n)<G q) ∧ (inner ℝ (a i • X q) m≤ -1 → G q<1/D n):=
    ((Filter.Eventually.and (finer (sh.eventually_lt_const zero_lt_one))
      (test ((D n)^2) (1/D n) (one_div_pos.mpr (dp n))))).exists
  choose k small run using choose
  let b(n:ℕ):=a (k n)/D n
  have bp(n:ℕ):0<b n:=div_pos (ap _) (dp n)
  refine ⟨b,bp,squeeze_zero (fun n=>(bp n).le) (fun n=>div_le_div_of_nonneg_right (small n).le (dp n).le)
    tendsto_one_div_add_atTop_nhds_zero_nat,?_⟩
  intro n q ball
  have same:a (k n) • X q=D n • (b n • X q):=by
    rw [smul_smul];congr 1;dsimp only [b];field_simp [(dp n).ne']
  have nb:‖a (k n) • X q‖≤(D n)^2:=by
    rw [same,norm_smul,Real.norm_of_nonneg (dp n).le,pow_two]
    exact mul_le_mul_of_nonneg_left ball (dp n).le
  have xx:=run n q nb
  rw [same,real_inner_smul_left] at xx
  constructor
  · intro h;apply xx.1
    simpa only [mul_comm] using (div_le_iff₀ (dp n)).mp h
  · intro h;apply xx.2
    have nn:inner ℝ (b n • X q) m≤ (-1)/D n:=by simpa only [neg_div] using h
    simpa only [mul_comm] using (le_div_iff₀ (dp n)).mp nn
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.material_sign_tests_on_unit_barriers_have_uniform_outer_rescalings
