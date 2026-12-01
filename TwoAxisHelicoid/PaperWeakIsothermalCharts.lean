import TwoAxisHelicoid.IsothermalComplexAtlas
import TwoAxisHelicoid.SurfaceParameterChartLift

/-! A merely differentiable oriented conformal chart on an actually
smooth embedded surface has a holomorphic transition to each smooth
oriented isothermal chart. No smoothness of the new chart is assumed. -/

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Matrix Filter Set Topology
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1600000

def WeakOrientedIsothermalChart {M : Type*} [TopologicalSpace M]
    (F N : M → Fin 3 → ℝ) (d : OpenPartialHomeomorph M ℂ) : Prop :=
  ∀ y∈d.target,DifferentiableAt ℝ (F ∘ d.symm) y ∧
    (∃ a : ℝ,0<a ∧ ∀ v : ℂ,
      fderiv ℝ (F ∘ d.symm) y v ⬝ᵥ fderiv ℝ (F ∘ d.symm) y v=a*normSq v) ∧
    0<surfaceTangentCross (F ∘ d.symm) y ⬝ᵥ N (d.symm y)

theorem weak_isothermal_transition_holomorphic {M : Type*} [TopologicalSpace M]
    {F N : M → Fin 3 → ℝ} (embedded : IsEmbedding F)
    {d e : OpenPartialHomeomorph M ℂ}
    (hd : WeakOrientedIsothermalChart F N d) (he : OrientedIsothermalChart F N e)
    {y : ℂ} (hy : y∈(d.symm.trans e).source) :
    DifferentiableAt ℂ (d.symm.trans e) y := by
  let f:=d.symm.trans e
  have hfy : f y∈e.target := e.map_source hy.2
  obtain ⟨D,hD,_⟩ := embedded_surface_parameter_chart_derivative embedded he.1 hy.2
    (hd y hy.1).1.hasFDerivAt
  have hf : DifferentiableAt ℝ f y := hD.differentiableAt
  have hY := (he.1 _ hfy).1.differentiableAt (by simp)
  have h : (F ∘ d.symm)=ᶠ[𝓝 y] (F ∘ e.symm) ∘ f := by
    filter_upwards [f.open_source.mem_nhds hy] with w hw
    exact (congrArg F (e.left_inv hw.2)).symm
  obtain ⟨_,⟨a,ha,hx⟩,hu⟩ := hd y hy.1
  obtain ⟨⟨b,hb,hyy⟩,hv⟩ := he.2 (f y) hfy
  apply oriented_isothermal_transition_differentiableAt h hY hf ha hb hx hyy
  let V:=surfaceTangentCross (F ∘ e.symm) (f y)
  let δ:=planeRealJacobian (fderiv ℝ f y)
  have hcross : surfaceTangentCross (F ∘ d.symm) y=δ • V :=
    surfaceTangentCross_coordinate_change h hY hf
  have hV : 0<V ⬝ᵥ N (d.symm y) := by
    change 0<V ⬝ᵥ N (e.symm (e (d.symm y))) at hv
    have hsrc : d.symm y∈e.source := hy.2
    rwa [e.left_inv hsrc] at hv
  rw [hcross,smul_dotProduct,smul_eq_mul] at hu
  have hδ : 0<δ := pos_of_mul_pos_left hu hV.le
  have hVV : 0<V ⬝ᵥ V := lt_of_le_of_ne
    (Finset.sum_nonneg fun i _ => mul_self_nonneg (V i)) (by
      intro hh
      have hz := dotProduct_self_eq_zero.mp hh.symm
      rw [hz,zero_dotProduct] at hV
      exact lt_irrefl _ hV)
  change 0<surfaceTangentCross (F ∘ d.symm) y ⬝ᵥ V
  rw [hcross,smul_dotProduct,smul_eq_mul]
  exact mul_pos hδ hVV

theorem weak_isothermal_chart_smooth_at {M : Type*} [TopologicalSpace M]
    {F N : M → Fin 3 → ℝ} (embedded : IsEmbedding F)
    {d e : OpenPartialHomeomorph M ℂ}
    (hd : WeakOrientedIsothermalChart F N d) (he : OrientedIsothermalChart F N e)
    {y : ℂ} (hy : y∈(d.symm.trans e).source) :
    ContDiffAt ℝ ∞ (F ∘ d.symm) y := by
  let f:=d.symm.trans e
  have hol : DifferentiableOn ℂ f f.source :=
    fun w hw => (weak_isothermal_transition_holomorphic embedded hd he hw).differentiableWithinAt
  have af : AnalyticAt ℂ f y := hol.analyticAt (f.open_source.mem_nhds hy)
  have smooth := (he.1 (f y) (e.map_source hy.2)).1.comp y (af.contDiffAt.restrict_scalars ℝ)
  apply smooth.congr_of_eventuallyEq
  filter_upwards [f.open_source.mem_nhds hy] with w hw
  exact (congrArg F (e.left_inv hw.2)).symm

theorem weak_isothermal_chart_regular {M : Type*} [TopologicalSpace M]
    {F N : M → Fin 3 → ℝ} (embedded : IsEmbedding F)
    (cover : ∀ x : M,∃ e : OpenPartialHomeomorph M ℂ,
      OrientedIsothermalChart F N e ∧ x∈e.source)
    {d : OpenPartialHomeomorph M ℂ} (hd : WeakOrientedIsothermalChart F N d) :
    RegularImmersionChart F d := by
  intro y hy
  obtain ⟨e,he,inside⟩ := cover (d.symm y)
  refine ⟨weak_isothermal_chart_smooth_at embedded hd he ⟨hy,inside⟩,?_⟩
  obtain ⟨a,ha,metric⟩ := (hd y hy).2.1
  exact (conformal_immersion_of_metric_factor _ ha metric).2.2

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.weak_isothermal_transition_holomorphic
#print axioms TwoAxisHelicoid.Paper.weak_isothermal_chart_smooth_at
#print axioms TwoAxisHelicoid.Paper.weak_isothermal_chart_regular
