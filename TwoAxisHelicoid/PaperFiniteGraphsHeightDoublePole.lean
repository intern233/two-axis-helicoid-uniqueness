import TwoAxisHelicoid.PaperDegreeOneUpperInjection
import TwoAxisHelicoid.PaperPhysicalGraphHeightProper
import TwoAxisHelicoid.PaperFiniteGraphSlabEscape

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric Topology Bornology
open scoped Topology Manifold ContDiff

/-- Escape alone gives a conformal puncture and a meromorphic height pole.
Upper-level injection on a cofinal set determines its degree, independent of
how the coordinate was extended across the compact core. -/
theorem raw_height_double_pole_of_upper_injection
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ,ℂ) ω M]
    (L : PeriodPair) (top : M ≃ₜ PuncturedPeriodTorus L) (W : M → ℂ)
    (hol : ∀ᶠ x in cocompact M, ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω W x)
    (escape : Tendsto (fun x => ‖W x‖) (cocompact M) atTop)
    {B : ℝ} {S : Set M} (hs : S ∈ cocompact M) (inj : InjOn W {x : M | x ∈ S ∧ B < (W x).re}) :
    ∃ E : PuncturedComplexEnd M, E.coord ∈ IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M ∧
      let H := W ∘ E.coord.symm
      MeromorphicAt H 0 ∧ meromorphicOrderAt H 0 = ((-1:ℤ):WithTop ℤ) ∧
        MeromorphicAt (deriv H) 0 ∧ meromorphicOrderAt (deriv H) 0 = ((-2:ℤ):WithTop ℤ) := by
  obtain ⟨E, hE⟩ := punctured_torus_conformal_puncture_of_escaping_holomorphic_function L top W hol escape
  let H := W ∘ E.coord.symm
  have ht : E.coord.target ∈ 𝓝[≠] (0 : ℂ) := by
    rw [E.target_eq]
    exact inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ E.radius_pos)) self_mem_nhdsWithin
  have hhol : ∀ᶠ z in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ H z := by
    filter_upwards [ht, E.from_zero.eventually hol] with z hz hW
    exact (contMDiffAt_iff_contDiffAt.mp (hW.comp z (contMDiffAt_symm_of_mem_maximalAtlas hE hz))).differentiableAt (by simp)
  obtain ⟨hm, hn, _⟩ := escaping_holomorphic_puncture_pole hhol (escape.comp E.from_zero)
  obtain ⟨m, hmo⟩ := WithTop.ne_top_iff_exists.mp hn.ne_top
  have hmneg : m < 0 := WithTop.coe_lt_coe.mp (by rw [hmo, WithTop.coe_zero]; exact hn)
  have hsimple : meromorphicOrderAt H 0 = ((-1 : ℤ) : WithTop ℤ) := by
    cases m with
    | ofNat j => exact ((Int.natCast_nonneg j).not_gt hmneg).elim
    | negSucc j =>
      have ho : meromorphicOrderAt H 0 = ((-(j.succ:ℤ):ℤ):WithTop ℤ) := hmo.symm
      have heq := height_pole_degree_one_of_upper_injection E (Nat.succ_pos j) hm ho hs inj
      have hj : j = 0 := Nat.succ.inj heq
      subst j
      exact hmo.symm
  exact ⟨E,hE,hm,hsimple,hm.deriv,meromorphicOrderAt_deriv_eq_sub_one (𝕜:=ℂ) (n:=(-1:ℤ)) (by norm_num) hsimple⟩

/-- A finite number of physical graph sheets over distorted log half-planes
suffice for the compactification and double height pole. Their coverage is
only used at bounded physical heights. -/
theorem height_double_pole_of_finite_graph_sheets
    {M ι : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ,ℂ) ω M] [Finite ι]
    (L : PeriodPair) (top : M ≃ₜ PuncturedPeriodTorus L) (W : M → ℂ)
    (hol : ∀ᶠ x in cocompact M, ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω W x)
    (h : M → ℝ) {b : ℝ} (re : ∀ᶠ x in cocompact M, h x = (W x).re + b)
    (Q : ι → ℂ → M) (cts : ∀ i, ContinuousOn (Q i) {z : ℂ | 0 ≤ z.re})
    (cover : ∀ H : ℝ, ∀ᶠ x in cocompact M, |h x| ≤ H → ∃ i : ι, ∃ z : ℂ, 0 ≤ z.re ∧ Q i z = x)
    (sheet : ∀ i : ι, let V := W ∘ Q i
      ∃ R K : ℝ, (∀ z ∈ halfRectTail R, ContDiffAt ℝ 1 V z) ∧ InjOn V (halfRectTail R) ∧
        (∀ z : ℂ, 0 < z.re → R < halfRectRadius z → 𝓝 (V z) ≤ Filter.map V (𝓝 z)) ∧
        (∀ z ∈ halfRectTail R, ‖fderiv ℝ V z‖ ^ 2 ≤ K * |(fderiv ℝ V z).det|) ∧
        (∀ l : ℝ, ∃ T : ℝ, ∀ t : ℝ, T < |t| → l ≤ |(V (⟨0,t⟩ : ℂ)).re|))
    {B : ℝ} {S : Set M} (hs : S ∈ cocompact M) (inj : InjOn W {x : M | x ∈ S ∧ B < (W x).re}) :
    ∃ E : PuncturedComplexEnd M, E.coord ∈ IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M ∧
      let H := W ∘ E.coord.symm
      MeromorphicAt H 0 ∧ meromorphicOrderAt H 0 = ((-1:ℤ):WithTop ℤ) ∧
        MeromorphicAt (deriv H) 0 ∧ meromorphicOrderAt (deriv H) 0 = ((-2:ℤ):WithTop ℤ) := by
  apply raw_height_double_pole_of_upper_injection L top W hol _ hs inj
  apply escape_of_finite_graph_slab_cover W h re Q cts cover
  intro i
  obtain ⟨R,K,sm,one,op,distortion,edge⟩ := sheet i
  exact physical_height_proper_on_graph_half_plane sm one op distortion edge

end TwoAxisHelicoid.Paper
