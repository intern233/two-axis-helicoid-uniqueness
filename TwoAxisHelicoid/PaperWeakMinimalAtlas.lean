import TwoAxisHelicoid.PaperWeakIsothermalCharts
import TwoAxisHelicoid.MinimalManifoldComplexStructure

/-! Upgrade the induced conformal atlas using the actual original smooth
minimal embedding. The new atlas is not assumed smooth or harmonic. -/

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Matrix Set Filter Topology InnerProductSpace
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1800000

theorem weak_minimal_oriented_cover {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    {F N : M → Fin 3 → ℝ} (embedded : IsEmbedding F)
    (regular : ∀ x,RegularImmersionChart F (chartAt ℂ x))
    (minimal : ∀ x,coordinateMeanCurvature (F ∘ (chartAt ℂ x).symm) (chartAt ℂ x x)=0)
    (normal : Continuous N)
    (weakCover : ∀ x : M,∃ d : OpenPartialHomeomorph M ℂ,
      WeakOrientedIsothermalChart F N d ∧ x∈d.source) :
    ∀ x : M,∃ e : OpenPartialHomeomorph M ℂ,OrientedIsothermalChart F N e ∧ x∈e.source := by
  intro x
  let e:=chartAt ℂ x
  have hx : x∈e.source := mem_chart_source ℂ x
  have hxe : e x∈e.target := e.map_source hx
  obtain ⟨d,hd,hxd⟩ := weakCover x
  let y:=d x
  have hyd : y∈d.target := d.map_source hxd
  have dxy : d.symm y=x := d.left_inv hxd
  let f:=d.symm.trans e
  have hy : y∈f.source := by
    change y∈d.target ∧ d.symm y∈e.source
    exact ⟨hyd,by rw [dxy];exact hx⟩
  obtain ⟨D,hD,_⟩ := embedded_surface_parameter_chart_derivative embedded (regular x) hy.2
    (hd y hyd).1.hasFDerivAt
  have hf : DifferentiableAt ℝ f y := hD.differentiableAt
  have hfy : f y=e x := by change e (d.symm y)=e x;rw [dxy]
  have hfyt : f y∈e.target := by rw [hfy];exact hxe
  have hY := ((regular x) _ hfyt).1.differentiableAt (by simp)
  have equal : (F ∘ d.symm)=ᶠ[𝓝 y] (F ∘ e.symm) ∘ f := by
    filter_upwards [f.open_source.mem_nhds hy] with w hw
    exact (congrArg F (e.left_inv hw.2)).symm
  have cross := surfaceTangentCross_coordinate_change equal hY hf
  have pos := (hd y hyd).2.2
  rw [cross,smul_dotProduct,smul_eq_mul,hfy,dxy] at pos
  have transverse : surfaceTangentCross (F ∘ e.symm) (e x) ⬝ᵥ N x≠0 := by
    intro hz
    rw [hz,mul_zero] at pos
    exact lt_irrefl _ pos
  apply minimal_patch_oriented_isothermal normal hx
    (((regular x) _ hxe).1.of_le (by norm_num)) ((regular x) _ hxe).2 _ transverse
  filter_upwards [e.open_target.mem_nhds hxe] with w hw
  exact minimal_surface_chart_meanCurvature_zero regular minimal (regular x) hw

theorem weak_minimal_chart_harmonic {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    {F N : M → Fin 3 → ℝ} (embedded : IsEmbedding F)
    (regular : ∀ x,RegularImmersionChart F (chartAt ℂ x))
    (minimal : ∀ x,coordinateMeanCurvature (F ∘ (chartAt ℂ x).symm) (chartAt ℂ x x)=0)
    (normal : Continuous N)
    (weakCover : ∀ x : M,∃ d : OpenPartialHomeomorph M ℂ,
      WeakOrientedIsothermalChart F N d ∧ x∈d.source)
    {d : OpenPartialHomeomorph M ℂ} (hd : WeakOrientedIsothermalChart F N d) :
    RegularImmersionChart F d ∧ ∀ y∈d.target,
      HarmonicAt (F ∘ d.symm) y ∧ ConformalCoordinateDerivatives (F ∘ d.symm) y := by
  have rd := weak_isothermal_chart_regular embedded
    (weak_minimal_oriented_cover embedded regular minimal normal weakCover) hd
  have conformal (w : ℂ) (hw : w∈d.target) : ConformalCoordinateDerivatives (F ∘ d.symm) w := by
    obtain ⟨a,ha,metric⟩ := (hd w hw).2.1
    obtain ⟨hh,ho,_⟩ := conformal_immersion_of_metric_factor _ ha metric
    exact (conformalCoordinateDerivatives_iff_dot (hd w hw).1).mpr ⟨hh,ho⟩
  refine ⟨rd,fun y hy => ⟨?_,conformal y hy⟩⟩
  apply conformal_minimal_chart_harmonicAt ((rd y hy).1.of_le (by norm_num))
    (Filter.Eventually.mono (d.open_target.mem_nhds hy) fun w hw => conformal w hw)
    (Filter.Eventually.mono (d.open_target.mem_nhds hy) fun w hw => (rd w hw).2)
  filter_upwards [d.open_target.mem_nhds hy] with w hw
  exact minimal_surface_chart_meanCurvature_zero regular minimal rd hw

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.weak_minimal_oriented_cover
#print axioms TwoAxisHelicoid.Paper.weak_minimal_chart_harmonic
