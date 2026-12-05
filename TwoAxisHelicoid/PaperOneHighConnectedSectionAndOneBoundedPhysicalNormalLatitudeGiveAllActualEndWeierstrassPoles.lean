import TwoAxisHelicoid.PaperBoundedGaussianCurvatureOnOneArbitraryActualGaussLatitudeForcesTheLogarithmicDoublePole
import TwoAxisHelicoid.PaperASingleConnectedGenericHighSectionOfTheActualRawSurfaceForcesTheHeightDoublePole
import TwoAxisHelicoid.PaperEndWeierstrassPoles
import TwoAxisHelicoid.GeometricDoublePolesWithoutGaussCount
import TwoAxisHelicoid.PaperStereographicGauss

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric Topology Function
open scoped Topology ContDiff Manifold

/-- Double poles in one genuine oriented end chart give the actual paper forms
with zero residues, a unique nonzero real pitch coefficient, and a holomorphic
difference in every genuine chart of the same prescribed complex structure. -/
theorem actual_double_poles_in_one_filled_chart_give_paper_end_weierstrass_poles_in_all_charts
    {M : Set E3} (raw : IsEmbeddedMinimalPuncturedTorus M) {N : E3 → E3}
    (normal : IsGeometricUnitNormalField M N) {S : ChartedSpace ℂ M} (hS : IsComplexStructureOf M N S) :
    letI := S
    ∀ (E₀ : PuncturedComplexEnd M), E₀.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M →
    let Y := (fun x:M => WithLp.ofLp (x:E3)) ∘ E₀.coord.symm
    MeromorphicAt (fun z => immersionComplexCoefficient Y z 2) 0 →
    meromorphicOrderAt (fun z => immersionComplexCoefficient Y z 2) 0=((-2:ℤ):WithTop ℤ) →
    MeromorphicAt (immersionGaussLogDerivative Y) 0 →
    meromorphicOrderAt (immersionGaussLogDerivative Y) 0=((-2:ℤ):WithTop ℤ) →
    ∀ E : PuncturedComplexEnd M, E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M → PaperEndWeierstrassPoles N E := by
  let _ := S
  let _ := hS.1
  intro E₀ hE₀ Y height heightOrder gauss gaussOrder
  let X : M → Fin 3 → ℝ:=fun x=>WithLp.ofLp (x:E3)
  have cx : Continuous X:=(PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3=>ℝ)).continuous.comp continuous_subtype_val
  obtain ⟨surf,hs⟩ := raw
  let emb := surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp surf.closedEmbedding
  let j : surf.carrier ≃ₜ M := emb.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hs)
  let top := j.symm.trans surf.topologicalType
  let _ := punctured_torus_is_path_connected surf.modelTorus
  let _ : ConnectedSpace M := top.symm.surjective.connectedSpace top.symm.continuous
  let _ := punctured_complex_curve_noncompact (0:PeriodTorus surf.modelTorus)
  let _ : NoncompactSpace M := ⟨fun h => noncompact_univ (PuncturedPeriodTorus surf.modelTorus) (by
    simpa only [image_univ,top.surjective.range_eq] using h.image top.continuous)⟩

  have clM : IsClosed M := hs ▸ emb.isClosed_range
  have closed : IsClosedEmbedding X := surfaceCartesianEquiv.toHomeomorph.isClosedEmbedding.comp clM.isClosedEmbedding_subtypeVal
  have charts : ∀ d∈atlas ℂ M,HarmonicImmersionChart X d := by
    intro d hd w hw
    obtain ⟨reg,harm⟩ := paper_induced_atlas_harmonic ⟨surf,hs⟩ hS normal.continuous normal.unit d hd
    exact ⟨fun j=>(harm w hw).1.comp_CLM (ContinuousLinearMap.proj j),(harm w hw).2,(reg w hw).2⟩
  obtain ⟨_,D,_,_,_,_⟩ := geometric_double_poles_give_height_end X closed charts ⟨E₀,hE₀,height,heightOrder,gauss,gaussOrder⟩
  intro E hE
  obtain ⟨hm,ho,hr,wm,wo,wr,difference,unique⟩ := D.poles_in_any_end cx charts E₀.connected_tails E hE
  have target : E.coord.target∈𝓝[≠] (0:ℂ) := by
    rw [E.target_eq]
    exact inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ E.radius_pos)) self_mem_nhdsWithin
  have he : paperChartHeight N E.coord =ᶠ[𝓝[≠] (0:ℂ)] fun z=>immersionComplexCoefficient (X ∘ E.coord.symm) z 2 :=
    Filter.mem_of_superset target (fun z hz=>(paper_chart_coefficients_actual ⟨surf,hs⟩ hS normal.continuous normal.unit E.coord hE z hz).1.self_of_nhds)
  have we : paperChartOmega N E.coord =ᶠ[𝓝[≠] (0:ℂ)] immersionGaussLogDerivative (X ∘ E.coord.symm) :=
    Filter.mem_of_superset target (fun z hz=>(paper_chart_coefficients_actual ⟨surf,hs⟩ hS normal.continuous normal.unit E.coord hE z hz).2.2)
  have res {f g : ℂ → ℂ} (hf : HasPunctureResidue f 0) (eq : g =ᶠ[𝓝[≠] (0:ℂ)] f) : HasPunctureResidue g 0 := by
    obtain ⟨F,hF⟩ := hf
    refine ⟨F,?_⟩
    filter_upwards [hF,eq] with z hz heq
    simpa only [heq] using hz
  refine ⟨hm.congr he.symm,(meromorphicOrderAt_congr he).trans ho,res hr he,
    wm.congr we.symm,(meromorphicOrderAt_congr we).trans wo,res wr we,D.pitch,D.pitch_ne,?_,?_⟩
  · obtain ⟨Q,aq,eq⟩ := difference
    refine ⟨Q,aq,?_⟩
    filter_upwards [eq,he,we] with z hz hh hw
    rw [hh,hw]
    exact hz
  · intro b hb
    apply (unique b).mp
    obtain ⟨Q,aq,eq⟩ := hb
    refine ⟨Q,aq,?_⟩
    filter_upwards [eq,he,we] with z hz hh hw
    rw [hh,hw] at hz
    exact hz

/-- A single high generic connected physical plane section fixes the height
direction. A Gaussian curvature bound restricted to any one prescribed normal
latitude in that frame then forces both actual differentials and their
holomorphic difference on every filled chart. -/
theorem one_connected_high_section_and_one_bounded_normal_latitude_give_all_actual_end_weierstrass_poles
    {M : Set E3} (raw : IsEmbeddedMinimalPuncturedTorus M) {N : E3 → E3}
    (normal : IsGeometricUnitNormalField M N) {S : ChartedSpace ℂ M} (hS : IsComplexStructureOf M N S) :
    letI := S
    ∀ (E₀ : PuncturedComplexEnd M), E₀.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M →
    let Y := (fun x:M => WithLp.ofLp (x:E3)) ∘ E₀.coord.symm
    ∃ B : Set ℝ, B.Countable ∧ ∃ D : ℝ, ∀ c : ℝ, D < |c| → c∉B →
    IsPreconnected {p:M | (p:E3) 2=c} →
    ∀ ν ∈ Ioo (-1:ℝ) 1, (∃ C : ℝ, 0≤C ∧ ∀ᶠ z in 𝓝[≠] (0:ℂ),
      (N (E₀.coord.symm z:E3)) 2=ν → |chartGaussianCurvature Y z|≤C) →
    ∀ E : PuncturedComplexEnd M, E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M → PaperEndWeierstrassPoles N E := by
  let _ := S
  let _ := hS.1
  intro E₀ hE₀ Y
  obtain ⟨B,count,D,detect⟩ := one_connected_high_generic_plane_section_of_the_original_punctured_torus_forces_its_height_double_pole raw normal hS E₀ hE₀
  refine ⟨B,count,D,?_⟩
  intro c high good connected ν hv curvature
  obtain ⟨hm,ho⟩ := detect c high good connected
  suffices gauss : MeromorphicAt (immersionGaussLogDerivative Y) 0 ∧
      meromorphicOrderAt (immersionGaussLogDerivative Y) 0=((-2:ℤ):WithTop ℤ) by
    exact actual_double_poles_in_one_filled_chart_give_paper_end_weierstrass_poles_in_all_charts raw normal hS E₀ hE₀ hm ho gauss.1 gauss.2
  obtain ⟨C,cp,bound⟩ := curvature
  let A := Real.sqrt ((1+ν)/(1-ν))
  have den : 0<1-ν := sub_pos.mpr hv.2
  have num : 0<1+ν := by linarith [hv.1]
  have ap : 0<A := Real.sqrt_pos.mpr (div_pos num den)
  apply bounded_gaussian_curvature_on_one_prescribed_actual_gauss_latitude_forces_the_logarithmic_double_pole raw normal hS E₀ hE₀ hm ho (Real.log A)
  refine ⟨C,cp,?_⟩
  obtain ⟨target,_,_,null,_⟩ := raw_annular_horizontal_chart_data raw normal hS E₀ hE₀
  have never := (meromorphicOrderAt_ne_top_iff_eventually_ne_zero hm).mp (show meromorphicOrderAt (fun z => immersionComplexCoefficient Y z 2) 0≠⊤ by rw [ho]; norm_num)
  filter_upwards [target,never,null,bound] with z hz non nn bd
  intro level
  apply bd
  let n := N (E₀.coord.symm z:E3)
  have eq : stereoGauss n=immersionGaussMap Y z :=
    (paper_maximal_chart_weierstrass raw hS normal.continuous normal.unit E₀.coord hE₀ z hz).2
  have nz : stereoGauss n≠0 := eq ▸ nullGauss_ne_zero_of_height nn non
  have np : n≠e3 := by intro e; apply nz; simp [e,stereoGauss,e3]
  have ns : ‖stereoGauss n‖=A := Real.log_injOn_pos (norm_pos_iff.mpr nz) ap (by simpa only [eq] using level)
  have sq := stereoGauss_norm_sq (normal.unit _ (E₀.coord.symm z).2) np
  have neq : 1-n 2≠0 := sub_ne_zero.mpr (fun e => np ((unit_normal_north_iff (normal.unit _ (E₀.coord.symm z).2)).mp e.symm))
  have vv : A^2=(1+ν)/(1-ν) := Real.sq_sqrt (div_pos num den).le
  rw [ns,vv] at sq
  have a := (div_eq_div_iff den.ne' neq).mp sq
  change n 2=ν
  linarith

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.actual_double_poles_in_one_filled_chart_give_paper_end_weierstrass_poles_in_all_charts
#print axioms TwoAxisHelicoid.Paper.one_connected_high_section_and_one_bounded_normal_latitude_give_all_actual_end_weierstrass_poles
