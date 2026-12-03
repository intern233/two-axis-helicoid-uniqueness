import TwoAxisHelicoid.MeasuredGaussHorizontalDirection
import TwoAxisHelicoid.AnnularBoundaryGaussLog
import TwoAxisHelicoid.EmbeddedLogarithmicPoleEnd

namespace TwoAxisHelicoid
open Complex Set Filter Metric Topology
open scoped Topology Manifold ContDiff

/-- The peripheral test is made on the spatial horizontal tangent, measured
in the surface chart. Any essential loop in a sufficiently small end collar
is enough. No count of interior Gauss points enters this reduction. -/
theorem geometric_end_from_essential_horizontal_tangent {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ,ℂ) ω M]
    [NoncompactSpace M] (X : M → Fin 3 → ℝ) (closedX : IsClosedEmbedding X)
    (charts : ∀ e∈atlas ℂ M, HarmonicImmersionChart X e) (A : GeometricDoublePoleEnd X)
    (peripheral : ∀ r : ℝ, 0<r → ∃ p : C(unitInterval,ℂ), p 1=p 0 ∧
      (∀ s, 0<‖p s‖ ∧ ‖p s‖<r) ∧
      (¬∃ k : C(unitInterval,ℂ), (∀ s, exp (k s)=p s) ∧ k 1=k 0) ∧
      ∃ L : C(unitInterval,ℂ), (∀ s, exp (L s)=horizontalLevelDirection (X ∘ A.endChart.coord.symm) (p s)) ∧ L 1=L 0) :
    ∃ D : GeometricExteriorCoordinate X, D.correction 0=0 ∧
      ∃ Q : ℂ → ℂ, AnalyticAt ℂ Q 0 ∧ ∀ᶠ z in 𝓝[≠] (0:ℂ),
        immersionGaussLogDerivative (X ∘ A.endChart.coord.symm) z-
          I*(D.pitch:ℂ)*immersionComplexCoefficient (X ∘ A.endChart.coord.symm) z 2=Q z := by
  let E := A.endChart
  let Y := X ∘ E.coord.symm
  let g := immersionGaussMap Y
  have chart := harmonic_immersion_chart_maximal charts A.holomorphic
  have order : meromorphicOrderAt (fun z => immersionComplexCoefficient Y z 2) 0≠⊤ := by rw [A.heightOrder]; decide
  have nz := (meromorphicOrderAt_ne_top_iff_eventually_ne_zero A.height).mp order
  have data : ∀ᶠ z in 𝓝[≠] (0:ℂ), DifferentiableAt ℝ Y z ∧ ComplexNull (immersionComplexCoefficient Y z) ∧
      immersionComplexCoefficient Y z 2≠0 ∧ AnalyticAt ℂ g z ∧ g z≠0 := by
    filter_upwards [nz,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) E.radius_pos)] with z hn notZero small
    have hz := chart z (E.mem_target_of_ball_ne small notZero)
    have ha (j : Fin 3) : AnalyticAt ℂ (fun v => immersionComplexCoefficient Y v j) z :=
      scalarComplexCoefficient_analyticAt (hz.1 j)
    have dy : DifferentiableAt ℝ Y z := (analyticAt_pi_iff.mpr (fun j => _root_.HarmonicAt.analyticAt (hz.1 j))).differentiableAt
    have null := immersionComplexCoefficient_null hz.2.1
    exact ⟨dy,null,hn,nullGauss_analyticAt_of_height ha null hn,nullGauss_ne_zero_of_height null hn⟩
  obtain ⟨R,Rp,good⟩ := Metric.mem_nhdsWithin_iff.mp data
  have regular {z : ℂ} (hp : 0<‖z‖) (hr : ‖z‖<R) :=
    good (show z∈ball (0:ℂ) R ∩ {0}ᶜ from ⟨mem_ball_zero_iff.mpr hr,norm_pos_iff.mp hp⟩)
  obtain ⟨p,closed,inside,essential,L,lifted,single⟩ := peripheral R Rp
  have cg : Continuous (fun s => g (p s)) := continuous_iff_continuousAt.mpr fun s =>
    (regular (inside s).1 (inside s).2).2.2.2.1.continuousAt.comp p.continuous.continuousAt
  obtain ⟨v,logv,fixed⟩ := gauss_log_of_horizontal_direction_log p closed
    (fun s => (regular (inside s).1 (inside s).2).1) (fun s => (regular (inside s).1 (inside s).2).2.1)
    (fun s => (regular (inside s).1 (inside s).2).2.2.1) cg L lifted single
  obtain ⟨H,correct,_⟩ := annular_gauss_log_from_essential_loop (g:=g) Rp
    (fun _ hp hr => (regular hp hr).2.2.2) p closed inside essential v logv fixed
  apply embedded_double_poles_and_gauss_log_give_exterior X closedX charts A (F:=H)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) Rp)] with z ne small
  exact correct z (norm_pos_iff.mpr ne) (mem_ball_zero_iff.mp small)

end TwoAxisHelicoid
