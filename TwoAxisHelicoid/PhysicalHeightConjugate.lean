import TwoAxisHelicoid.HarmonicEndPrimitive
import TwoAxisHelicoid.PaperActualWeierstrassCoefficients
import TwoAxisHelicoid.PaperGeometricInducedAtlas
import TwoAxisHelicoid.UnmarkedAnalyticAnnularCollar
import TwoAxisHelicoid.AnnularEndInverseEscape
import TwoAxisHelicoid.PuncturedCurveNoncompact

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Metric InnerProductSpace
open scoped Topology ContDiff Manifold

private theorem analytic_derivative_eq_real_part_coefficient {F : ℂ → ℂ} {h : ℂ → ℝ} {z : ℂ}
    (an : AnalyticAt ℂ F z) (eq : h=ᶠ[𝓝 z] reCLM ∘ F) :
    deriv F z=scalarComplexCoefficient h z := by
  have hd := (reCLM.hasFDerivAt.comp z (an.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ)).congr_of_eventuallyEq eq
  rw [scalarComplexCoefficient,hd.fderiv]
  change deriv F z=((1*deriv F z).re:ℂ)-I*((I*deriv F z).re:ℂ)
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]

/-- The physical height on the bare minimal punctured torus, in the induced atlas
of the specified normal, has a single-valued conjugate on a cofinal open part.
Its differential is the literal height-plus-Hodge covector in every maximal chart. -/
theorem paper_height_conjugate_on_raw_end {M : Set E3} (hM : IsEmbeddedMinimalPuncturedTorus M)
    {N : E3 → E3} (normal : IsGeometricUnitNormalField M N)
    {S : ChartedSpace ℂ M} (hS : IsComplexStructureOf M N S) :
    letI := S
    ∃ K : Set M, IsCompact K ∧ IsOpen Kᶜ ∧ ∃ Z : M → ℂ,
      (∀ x∉K, (Z x).re=(x:E3) 2 ∧ ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω Z x) ∧
      ∀ c∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M, ∀ z∈c.target, c.symm z∉K →
        HasDerivAt (Z ∘ c.symm) (paperChartHeight N c z) z := by
  let _ := S
  let _ := hS.1
  let h (x : M) := (x:E3) 2
  obtain ⟨s,hs⟩ := hM
  let C := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
  have emb : IsEmbedding (coordinateToEuclidean ∘ s.position) :=
    C.symm.toHomeomorph.isEmbedding.comp s.closedEmbedding.isEmbedding
  let j : s.carrier ≃ₜ M := emb.toHomeomorph.trans (Homeomorph.setCongr hs)
  have charts := paper_induced_atlas_harmonic (M:=M) ⟨s,hs⟩ hS normal.continuous normal.unit
  have harm (i : M) (z : ℂ) (hz : z∈(chartAt ℂ i).target) : HarmonicAt (h ∘ (chartAt ℂ i).symm) z :=
    ((charts (chartAt ℂ i) (chart_mem_atlas ℂ i)).2 z hz).1.comp_CLM (ContinuousLinearMap.proj (2:Fin 3))
  obtain ⟨K,kc,ko,Z,data⟩ := harmonic_real_part_on_punctured_torus_end s.modelTorus (j.symm.trans s.topologicalType) h harm
  refine ⟨K,kc,ko,Z,data,?_⟩
  intro c hc z hz outside
  have an : AnalyticAt ℂ (Z ∘ c.symm) z := ((data _ outside).2.comp z
    (contMDiffAt_symm_of_mem_maximalAtlas hc hz)).contDiffAt.analyticAt
  have eq : h ∘ c.symm=ᶠ[𝓝 z] reCLM ∘ (Z ∘ c.symm) := by
    filter_upwards [(c.symm.continuousAt hz).eventually (ko.mem_nhds outside)] with w hw using (data _ hw).1.symm
  have coeff := ((paper_chart_coefficients_actual (M:=M) ⟨s,hs⟩ hS normal.continuous normal.unit c hc z hz).1).self_of_nhds
  have ider : deriv (Z ∘ c.symm) z=paperChartHeight N c z :=
    (analytic_derivative_eq_real_part_coefficient an eq).trans coeff.symm
  exact ider ▸ an.differentiableAt.hasDerivAt

/-- The cofinal annulus and its single-valued height primitive are simultaneously
constructed from the final paper's raw surface and a choice of geometric normal.
The theorem includes the finite-modulus case and does not assume the end compactifies. -/
theorem paper_raw_round_collar_with_height_primitive {M : Set E3} (hM : IsEmbeddedMinimalPuncturedTorus M)
    {N : E3 → E3} (normal : IsGeometricUnitNormalField M N) :
    ∃ S : ChartedSpace ℂ M, IsComplexStructureOf M N S ∧
      letI := S
      ∃ (c : OpenPartialHomeomorph M ℂ) (r t R : ℝ) (Z : M → ℂ), 0≤r ∧ r<t ∧ t≤R ∧
        c∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M ∧ IsCompact c.sourceᶜ ∧
        c.target={z : ℂ | r<‖z‖ ∧ ‖z‖<R} ∧ Tendsto (fun x => ‖c x‖) (cocompact M) (𝓝 r) ∧
        ∀ z : ℂ, r<‖z‖ → ‖z‖<t → (Z (c.symm z)).re=(c.symm z:E3) 2 ∧
          HasDerivAt (Z ∘ c.symm) (paperChartHeight N c z) z := by
  obtain ⟨S,hS⟩ := geometric_unit_normal_has_induced_atlas hM normal
  refine ⟨S,hS,?_⟩
  let _ := S
  let _ := hS.1
  obtain ⟨K,kc,ko,Z,data,derivative⟩ := paper_height_conjugate_on_raw_end hM normal hS
  obtain ⟨s,hs⟩ := hM
  let C := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
  have emb : IsEmbedding (coordinateToEuclidean ∘ s.position) :=
    C.symm.toHomeomorph.isEmbedding.comp s.closedEmbedding.isEmbedding
  let j : s.carrier ≃ₜ M := emb.toHomeomorph.trans (Homeomorph.setCongr hs)
  obtain ⟨c,r,R,hr,lt,hol,core,tar,lim⟩ := unmarked_analytic_handle_round_collar (j.symm.trans s.topologicalType)
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace ℂ M
  let top := j.symm.trans s.topologicalType
  let _ := periodTorus_compactSpace s.modelTorus
  let _ := punctured_complex_curve_noncompact (0 : PeriodTorus s.modelTorus)
  let _ : NoncompactSpace M := ⟨fun v => noncompact_univ (PuncturedPeriodTorus s.modelTorus) (by
    simpa only [image_univ,top.surjective.range_eq] using v.image top.continuous)⟩
  obtain ⟨t,tp,esc⟩ := annular_end_inverse_escapes c hr lt tar core lim kc
  refine ⟨c,r,min t R,R,Z,hr,lt_min tp lt,min_le_right _ _,hol,core,tar,lim,?_⟩
  intro z rz zt
  have oz := esc z rz (zt.trans_le (min_le_left _ _))
  have target : z∈c.target := tar ▸ ⟨rz,zt.trans_le (min_le_right _ _)⟩
  exact ⟨(data _ oz).1,derivative c hol z target oz⟩

end TwoAxisHelicoid.Paper
