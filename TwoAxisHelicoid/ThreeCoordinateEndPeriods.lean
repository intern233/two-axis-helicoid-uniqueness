import TwoAxisHelicoid.PhysicalHeightConjugate
import Mathlib.MeasureTheory.Integral.CircleIntegral

/-! All three actual conformal coordinate differentials on a torus end have
zero peripheral complex period, including when the conformal collar has positive
inner radius. Both their periods and their conjugate heights are constructed. -/

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Metric InnerProductSpace MeasureTheory
open scoped Topology ContDiff Manifold

private theorem coordinate_derivative {F : ℂ → ℂ} {h : ℂ → ℝ} {z : ℂ}
    (an : AnalyticAt ℂ F z) (eq : h=ᶠ[𝓝 z] reCLM ∘ F) :
    deriv F z=scalarComplexCoefficient h z := by
  have hd := (reCLM.hasFDerivAt.comp z (an.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ)).congr_of_eventuallyEq eq
  rw [scalarComplexCoefficient,hd.fderiv]
  change deriv F z=((1*deriv F z).re:ℂ)-I*((I*deriv F z).re:ℂ)
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]

/-- On any cofinal round holomorphic collar, a raw minimal once-punctured torus
has a single-valued holomorphic conjugate for each of its three physical coordinates
on a common subannulus. In particular all three complex peripheral periods vanish. -/
theorem paper_three_annular_coordinate_periods {M : Set E3} (hM : IsEmbeddedMinimalPuncturedTorus M)
    {N : E3 → E3} (normal : IsGeometricUnitNormalField M N)
    {S : ChartedSpace ℂ M} (hS : IsComplexStructureOf M N S) :
    letI := S
    ∀ (c : OpenPartialHomeomorph M ℂ) (r R : ℝ), 0≤r → r<R →
      c∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M → IsCompact c.sourceᶜ →
      c.target={z : ℂ | r<‖z‖ ∧ ‖z‖<R} → Tendsto (fun x => ‖c x‖) (cocompact M) (𝓝 r) →
      ∃ t : ℝ, r<t ∧ t≤R ∧ ∃ F : Fin 3 → ℂ → ℂ,
        (∀ j z, r<‖z‖ → ‖z‖<t → (F j z).re=(c.symm z:E3) j ∧
          HasDerivAt (F j) (immersionComplexCoefficient ((fun x : M => WithLp.ofLp (x:E3)) ∘ c.symm) z j) z) ∧
        (∀ j (ρ : ℝ), r<ρ → ρ<t →
          (∮ z in C(0,ρ), immersionComplexCoefficient ((fun x : M => WithLp.ofLp (x:E3)) ∘ c.symm) z j)=0) := by
  let _ := S
  let _ := hS.1
  intro c r R hr lt hc core target lim
  obtain ⟨s,hs⟩ := hM
  let C := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
  have emb : IsEmbedding (coordinateToEuclidean ∘ s.position) :=
    C.symm.toHomeomorph.isEmbedding.comp s.closedEmbedding.isEmbedding
  let j : s.carrier ≃ₜ M := emb.toHomeomorph.trans (Homeomorph.setCongr hs)
  let top := j.symm.trans s.topologicalType
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace ℂ M
  let _ := periodTorus_compactSpace s.modelTorus
  let _ := punctured_complex_curve_noncompact (0 : PeriodTorus s.modelTorus)
  let _ : NoncompactSpace M := ⟨fun v => noncompact_univ (PuncturedPeriodTorus s.modelTorus) (by
    simpa only [image_univ,top.surjective.range_eq] using v.image top.continuous)⟩
  let h (j : Fin 3) (x : M) := (x:E3) j
  have charts := paper_induced_atlas_harmonic (M:=M) ⟨s,hs⟩ hS normal.continuous normal.unit
  have harm (j : Fin 3) (i : M) (z : ℂ) (hz : z∈(chartAt ℂ i).target) :
      HarmonicAt (h j ∘ (chartAt ℂ i).symm) z :=
    ((charts (chartAt ℂ i) (chart_mem_atlas ℂ i)).2 z hz).1.comp_CLM (ContinuousLinearMap.proj j)
  choose K kc ko g valid using fun j : Fin 3 =>
    harmonic_real_part_on_punctured_torus_end s.modelTorus top (h j) (harm j)
  have compact : IsCompact (⋃ i, K i) := isCompact_iUnion kc
  obtain ⟨b,bp,esc⟩ := annular_end_inverse_escapes c hr lt target core lim compact
  let t := min b R
  let F (j : Fin 3) := g j ∘ c.symm
  have data (i : Fin 3) (z : ℂ) (rz : r<‖z‖) (zt : ‖z‖<t) :
      (F i z).re=(c.symm z:E3) i ∧
        HasDerivAt (F i) (immersionComplexCoefficient ((fun x : M => WithLp.ofLp (x:E3)) ∘ c.symm) z i) z := by
    have oz : c.symm z∉K i := fun mem => esc z rz (zt.trans_le (min_le_left _ _)) (mem_iUnion.mpr ⟨i,mem⟩)
    have cz : z∈c.target := target ▸ ⟨rz,zt.trans_le (min_le_right _ _)⟩
    have an : AnalyticAt ℂ (F i) z := ((valid i _ oz).2.comp z
      (contMDiffAt_symm_of_mem_maximalAtlas hc cz)).contDiffAt.analyticAt
    have eq : h i ∘ c.symm=ᶠ[𝓝 z] reCLM ∘ F i := by
      filter_upwards [(c.symm.continuousAt cz).eventually ((ko i).mem_nhds oz)] with w hw using (valid i _ hw).1.symm
    have de := coordinate_derivative an eq
    refine ⟨(valid i _ oz).1,?_⟩
    change HasDerivAt (F i) (scalarComplexCoefficient (h i ∘ c.symm) z) z
    rw [←de]
    exact an.differentiableAt.hasDerivAt
  refine ⟨t,lt_min bp lt,min_le_right _ _,F,data,?_⟩
  intro i ρ rρ ρt
  apply circleIntegral.integral_eq_zero_of_hasDerivWithinAt (f := F i) (hr.trans rρ.le)
  intro z hz
  have rad : ‖z‖=ρ := by simpa only [mem_sphere,dist_zero_right] using hz
  exact (data i z (rad ▸ rρ) (rad ▸ ρt)).2.hasDerivWithinAt

end TwoAxisHelicoid.Paper
