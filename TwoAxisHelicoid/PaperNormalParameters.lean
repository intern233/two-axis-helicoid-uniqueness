import TwoAxisHelicoid.PaperInducedSchwarz
import TwoAxisHelicoid.EmbeddedHalfTurnNormalSign

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Topology Matrix InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- The given normal in the actual induced complex atlas is orthogonal
to every genuine inclusion-chart differential. -/
theorem paper_induced_chart_normal_perpendicular {M:Set E3} {N:E3 → E3}
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S) :
    letI:=S
    ∀ d∈atlas ℂ M,∀ z∈d.target,∀ v:ℂ,
      fderiv ℝ ((fun x:M => WithLp.ofLp (x:E3))∘d.symm) z v ⬝ᵥ
        WithLp.ofLp (N (d.symm z))=0 := by
  let _:=S
  intro d hd z hz v
  obtain ⟨D,hD,_,_,_,c,hc,cross⟩ := hS.2 d hd z hz
  have orth : ⟪D v,cross3 (D 1) (D I)⟫=0 := by
    rw [paper_real_linear_complex_expansion D v,inner_add_left,
      real_inner_smul_left,real_inner_smul_left]
    have a : ⟪D 1,cross3 (D 1) (D I)⟫=0 := by
      rw [inner_eq_dot]
      exact dot_self_cross _ _
    have b : ⟪D I,cross3 (D 1) (D I)⟫=0 := by
      rw [inner_eq_dot]
      exact dot_cross_self _ _
    rw [a,b,mul_zero,mul_zero,add_zero]
  rw [cross,real_inner_smul_right] at orth
  have hn : ⟪D v,N (d.symm z)⟫=0 := (mul_eq_zero.mp orth).resolve_left hc.ne'
  have dC := surfaceCartesianEquiv.hasFDerivAt.comp z hD
  change fderiv ℝ (surfaceCartesianEquiv∘(fun w => ((d.symm w:M):E3))) z v ⬝ᵥ
    WithLp.ofLp (N (d.symm z))=0
  rw [dC.fderiv]
  exact (inner_eq_dot _ _).symm.trans hn

/-- Any genuinely differentiable map whose image lies locally in M
has differential perpendicular to the specified normal N. Normality
is deduced from the given induced atlas, not assumed for the map. -/
theorem paper_parameter_normal {D:Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {M:Set E3} (hM:IsEmbeddedMinimalPuncturedTorus M) {N:E3 → E3}
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (normal:ContinuousOn N M) (unit:∀ x∈M,‖N x‖=1)
    {X:D → E3} {z:D} {A:D →L[ℝ] E3} (derivative:HasFDerivAt X A z)
    (inside:∀ᶠ w in 𝓝 z,X w∈M) (v:D) : ⟪A v,N (X z)⟫=0 := by
  classical
  let _:=S
  let q:M:=⟨X z,inside.self_of_nhds⟩
  let φ:D → M:=fun w => if h:X w∈M then ⟨X w,h⟩ else q
  let F:M → Fin 3 → ℝ:=fun x => WithLp.ofLp (x:E3)
  have center:φ z=q := by simp only [φ,dite_eq_left inside.self_of_nhds];rfl
  have equal:F∘φ =ᶠ[𝓝 z] surfaceCartesianEquiv∘X := by
    filter_upwards [inside] with w hw
    simp only [Function.comp_apply,φ,dite_eq_left hw,F]
    rfl
  have dφ : HasFDerivAt (F∘φ) (surfaceCartesianEquiv.toContinuousLinearMap.comp A) z :=
    (surfaceCartesianEquiv.hasFDerivAt.comp z derivative).congr_of_eventuallyEq equal
  have embedded:IsEmbedding F:=surfaceCartesianEquiv.toHomeomorph.isEmbedding.comp
    Topology.IsEmbedding.subtypeVal
  have regular:= (paper_induced_atlas_harmonic hM hS normal unit
    (chartAt ℂ q) (chart_mem_atlas ℂ q)).1
  obtain ⟨J,_,factor⟩:=embedded_surface_parameter_chart_derivative embedded regular
    (show φ z∈(chartAt ℂ q).source by rw [center];exact mem_chart_source ℂ q) dφ
  have hn:=paper_induced_chart_normal_perpendicular hS (chartAt ℂ q)
    (chart_mem_atlas ℂ q) ((chartAt ℂ q) (φ z))
    ((chartAt ℂ q).map_source (by rw [center];exact mem_chart_source ℂ q)) (J v)
  have fval:=congrArg (fun T:D→L[ℝ] (Fin 3 → ℝ) => T v) factor
  change fderiv ℝ (F∘(chartAt ℂ q).symm) ((chartAt ℂ q) (φ z)) (J v)=
    surfaceCartesianEquiv (A v) at fval
  rw [← inner_eq_dot,fval] at hn
  have inv : (chartAt ℂ q).symm ((chartAt ℂ q) (φ z))=q := by
    rw [center,(chartAt ℂ q).left_inv (mem_chart_source ℂ q)]
  change ⟪coordinateToEuclidean (surfaceCartesianEquiv (A v)),N ((chartAt ℂ q).symm ((chartAt ℂ q) (φ z)))⟫=0 at hn
  rw [surfaceEuclidean_toCartesian,inv] at hn
  exact hn

/-- On the whole actual vertical axis, every given unit normal has
zero vertical component. -/
theorem paper_vertical_axis_normal_horizontal {M:Set E3}
    (hM:IsEmbeddedMinimalPuncturedTorus M) {N:E3 → E3}
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (normal:ContinuousOn N M) (unit:∀ x∈M,‖N x‖=1)
    (axis:x3Axis⊆M) (s:ℝ) : (N (coordinateToEuclidean ![0,0,s])) 2=0 := by
  have de : HasDerivAt (fun t:ℝ => coordinateToEuclidean ![0,0,t]) e3 s := by
    apply coordinateToEuclidean.hasFDerivAt.comp_hasDerivAt
    apply hasDerivAt_pi.mpr
    intro j
    fin_cases j <;> dsimp
    · exact hasDerivAt_const s 0
    · exact hasDerivAt_const s 0
    · exact hasDerivAt_id s
  have h:=paper_parameter_normal hM hS normal unit de.hasFDerivAt
    (Eventually.of_forall (fun t => axis ⟨t,rfl⟩)) 1
  simp only [ContinuousLinearMap.toSpanSingleton_apply,one_smul] at h
  rw [real_inner_comm,inner_e3] at h
  exact h

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_induced_chart_normal_perpendicular
#print axioms TwoAxisHelicoid.Paper.paper_parameter_normal
#print axioms TwoAxisHelicoid.Paper.paper_vertical_axis_normal_horizontal
