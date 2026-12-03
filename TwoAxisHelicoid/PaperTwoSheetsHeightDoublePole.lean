import TwoAxisHelicoid.PaperTwoSheetHeightDegree
import TwoAxisHelicoid.PaperFiniteGraphsHeightDoublePole

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric Topology Bornology
open scoped Topology Manifold ContDiff NNReal

/-- Two sheets covering the bounded-height end fix the degree without any
assumption on the components of the high superlevels. One fixed horizontal
level on one sheet is enough for the degree argument. -/
theorem height_double_pole_of_two_level_sheets
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ,ℂ) ω M]
    (L : PeriodPair) (top : M ≃ₜ PuncturedPeriodTorus L) (W : M → ℂ)
    (hol : ∀ᶠ x in cocompact M, ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω W x)
    (h : M → ℝ) {b : ℝ} (re : ∀ᶠ x in cocompact M, h x = (W x).re + b)
    (Q : Bool → ℂ → M) (cts : ∀ i, ContinuousOn (Q i) {z : ℂ | 0 ≤ z.re})
    (cover : ∀ H : ℝ, ∀ᶠ x in cocompact M, |h x| ≤ H → ∃ i : Bool, ∃ z : ℂ, 0 ≤ z.re ∧ Q i z = x)
    (far : ∀ i : Bool, ∀ l : ℝ, ∃ T : ℝ, ∀ z : ℂ, 0 ≤ z.re → T < ‖z‖ → l ≤ ‖W (Q i z)‖)
    (one : InjOn (W ∘ Q true) {z : ℂ | 0 ≤ z.re})
    (side : (∃ C : ℝ, ∀ z : ℂ, 0 ≤ z.re → (W (Q false z)).re = 0 → (W (Q false z)).im ≤ C) ∨
      (∃ C : ℝ, ∀ z : ℂ, 0 ≤ z.re → (W (Q false z)).re = 0 → C ≤ (W (Q false z)).im)) :
    ∃ E : PuncturedComplexEnd M, E.coord ∈ IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M ∧
      let H := W ∘ E.coord.symm
      MeromorphicAt H 0 ∧ meromorphicOrderAt H 0 = ((-1:ℤ):WithTop ℤ) ∧
        MeromorphicAt (deriv H) 0 ∧ meromorphicOrderAt (deriv H) 0 = ((-2:ℤ):WithTop ℤ) := by
  have escape := escape_of_finite_graph_slab_cover W h re Q cts cover far
  obtain ⟨E,hE⟩ := punctured_torus_conformal_puncture_of_escaping_holomorphic_function L top W hol escape
  let H := W ∘ E.coord.symm
  have ht : E.coord.target ∈ 𝓝[≠] (0 : ℂ) := by
    rw [E.target_eq]
    exact inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ E.radius_pos)) self_mem_nhdsWithin
  have hhol : ∀ᶠ z in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ H z := by
    filter_upwards [ht,E.from_zero.eventually hol] with z hz hW
    exact (contMDiffAt_iff_contDiffAt.mp (hW.comp z (contMDiffAt_symm_of_mem_maximalAtlas hE hz))).differentiableAt (by simp)
  obtain ⟨hm,hn,_⟩ := escaping_holomorphic_puncture_pole hhol (escape.comp E.from_zero)
  obtain ⟨m,hmo⟩ := WithTop.ne_top_iff_exists.mp hn.ne_top
  have hmneg : m < 0 := WithTop.coe_lt_coe.mp (by rw [hmo, WithTop.coe_zero]; exact hn)
  let A := {z : ℂ | 0 ≤ z.re}
  let U := Q false '' A
  let V := Q true '' A
  let S := {x : M | (W x).re = 0 → x ∈ U ∪ V}
  have cofinal : S ∈ cocompact M := by
    filter_upwards [re,cover |b|] with x hx cov
    intro zero
    obtain ⟨i,z,zx,eq⟩ := cov (by rw [hx,zero,zero_add])
    cases i
    · exact Or.inl ⟨z,zx,eq⟩
    · exact Or.inr ⟨z,zx,eq⟩
  have vi : InjOn W V := by
    rintro _ ⟨x,xh,rfl⟩ _ ⟨y,yh,rfl⟩ eq
    exact congrArg (Q true) (one xh yh eq)
  have boundU : (∃ C : ℝ, ∀ x ∈ U, (W x).re = 0 → (W x).im ≤ C) ∨
      (∃ C : ℝ, ∀ x ∈ U, (W x).re = 0 → C ≤ (W x).im) := by
    rcases side with ⟨C,s⟩|⟨C,s⟩
    · exact Or.inl ⟨C,by rintro _ ⟨z,zx,rfl⟩; exact s z zx⟩
    · exact Or.inr ⟨C,by rintro _ ⟨z,zx,rfl⟩; exact s z zx⟩
  have hsimple : meromorphicOrderAt H 0 = ((-1 : ℤ) : WithTop ℤ) := by
    cases m with
    | ofNat i => exact ((Int.natCast_nonneg i).not_gt hmneg).elim
    | negSucc i =>
      have ho : meromorphicOrderAt H 0 = ((-(i.succ:ℤ):ℤ):WithTop ℤ) := hmo.symm
      have he := pole_degree_one_of_two_level_sheets E (Nat.succ_pos i) hm ho cofinal
        (fun _ hx => hx) vi boundU
      have zero : i = 0 := Nat.succ.inj he
      subst i
      exact hmo.symm
  exact ⟨E,hE,hm,hsimple,hm.deriv,meromorphicOrderAt_deriv_eq_sub_one (𝕜:=ℂ) (n:=(-1:ℤ)) (by norm_num) hsimple⟩

end TwoAxisHelicoid.Paper
