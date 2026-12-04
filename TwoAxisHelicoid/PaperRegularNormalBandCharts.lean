import TwoAxisHelicoid.PaperOpenNormalCoordinateBand

/-! Invertibility of the complete normal-coordinate differential holds in
every genuine surface chart containing the point. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology
open scoped Topology ContDiff Manifold
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

theorem spinCoordinateRegular.in_chart {f : ℂ→Y} {z : ℂ} (reg : spinCoordinateRegular f z)
    (y : Y) (my : f z∈(chartAt ℂ y).source) :
    ∃ L : ℂ ≃L[ℝ] ℂ,HasStrictFDerivAt (chartAt ℂ y ∘ f) (L:ℂ→L[ℝ]ℂ) z := by
  obtain ⟨sm,b,mb,inv⟩ := reg
  let c := chartAt ℂ b
  let h := chartAt ℂ y
  let T := c ∘ h.symm
  let G := h ∘ f
  have sg : ContDiffAt ℝ 1 G z := (((smoothSurfaceChart_at y my).of_le (by simp)).comp z sm).contDiffAt
  have st : DifferentiableAt ℝ T (G z) := ((spin_transition_holomorphic y b _ my mb).differentiableAt (by simp)).restrictScalars ℝ
  have agree : c ∘ f =ᶠ[𝓝 z] T ∘ G := by
    filter_upwards [sm.continuousAt (h.open_source.mem_nhds my)] with q hq
    exact congrArg c (h.left_inv hq).symm
  have d := (st.hasFDerivAt.comp z (sg.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq agree
  let A := fderiv ℝ G z
  have inj : Function.Injective A := by
    obtain ⟨e,fe⟩ := inv
    apply (injective_iff_map_eq_zero _).mpr
    intro p pz
    apply e.injective
    rw [map_zero]
    have eq := congrArg (fun L : ℂ→L[ℝ]ℂ=>L p) (fe.trans d.fderiv)
    change e p=(fderiv ℝ T (G z)) (A p) at eq
    rwa [pz,map_zero] at eq
  let L := (LinearEquiv.ofInjectiveEndo A.toLinearMap inj).toContinuousLinearEquiv
  exact ⟨L,sg.hasStrictFDerivAt (by simp)⟩

omit [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y] in
theorem spinCollar_parallel_parameter {u : C(OrientationCircle,Y)} (K : SpinAnnularCollar u) (s : ℝ)
    (F : SpinThickMap Y) {δ : ℝ} (equation : ∀ p,K.chart p=F (p.1,δ*p.2)) (t : ℝ) :
    K.chart ((t:OrientationCircle),s)=spinThickParameter F ((t:ℂ)+((δ*s:ℝ):ℂ)*I) := by
  rw [equation]
  simp [spinThickParameter]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinCoordinateRegular.in_chart
