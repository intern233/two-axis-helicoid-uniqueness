import TwoAxisHelicoid.CoordinateConormalDivergence
import TwoAxisHelicoid.HarmonicChartWeingartenFrame
import TwoAxisHelicoid.NormalVariationFrame

/-!
The minimal-graph equation over a minimal surface (CM I Lemma II.2.10 /
CM II Lemma 2.4), in a regular harmonic conformal chart.

For a regular harmonic conformal chart `X` with unit normal `N`, write
`g = |X_x|²`, and `b,c` for the second fundamental form entries of the
Weingarten frame. For a normal graph `Y = X + uN` the first fundamental
form of `Y` is an explicit polynomial in `g,b,c,u,u_x,u_y`. If `Y` is
minimal, the first variation of its area along the normal field `φN`
vanishes; this is exactly the weak divergence-form minimal-graph equation
`∫ ⟨M∇u,∇φ⟩ + s φ = 0` with explicit coefficients.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter MeasureTheory Matrix InnerProductSpace
open scoped Topology ContDiff

/-- `E = |Y_x|²` for the normal graph `Y = X + uN`. -/
noncomputable def normalGraphE (g b c u ux _uy : ℝ) : ℝ := g-2*u*b+u^2*((b^2+c^2)/g)+ux^2

/-- `F = ⟪Y_x,Y_y⟫` for the normal graph. -/
noncomputable def normalGraphF (_g _b c u ux uy : ℝ) : ℝ := -2*u*c+ux*uy

/-- `G = |Y_y|²` for the normal graph. -/
noncomputable def normalGraphG (g b c u _ux uy : ℝ) : ℝ := g+2*u*b+u^2*((b^2+c^2)/g)+uy^2

/-- The area density `√(EG-F²)` of the normal graph. -/
noncomputable def normalGraphArea (g b c u ux uy : ℝ) : ℝ :=
  Real.sqrt (normalGraphE g b c u ux uy*normalGraphG g b c u ux uy-normalGraphF g b c u ux uy^2)

/-- The first component of the flux `M∇u`, `M = √g_Y g_Y⁻¹`. -/
noncomputable def normalGraphFluxX (g b c u ux uy : ℝ) : ℝ :=
  (normalGraphG g b c u ux uy*ux-normalGraphF g b c u ux uy*uy)/normalGraphArea g b c u ux uy

/-- The second component of the flux. -/
noncomputable def normalGraphFluxY (g b c u ux uy : ℝ) : ℝ :=
  (normalGraphE g b c u ux uy*uy-normalGraphF g b c u ux uy*ux)/normalGraphArea g b c u ux uy

/-- The zeroth-order term of the weak minimal-graph equation. -/
noncomputable def normalGraphSource (g b c u ux uy : ℝ) : ℝ :=
  (normalGraphG g b c u ux uy*(-b+u*((b^2+c^2)/g))+normalGraphE g b c u ux uy*(b+u*((b^2+c^2)/g))+
    2*c*normalGraphF g b c u ux uy)/normalGraphArea g b c u ux uy

/-- The conformal factor `|X_x|²` of the chart. -/
noncomputable def normalGraphChartMetric (X : ℂ → Fin 3 → ℝ) (z : ℂ) : ℝ :=
  planePartial 1 X z ⬝ᵥ planePartial 1 X z

/-- The Weingarten-frame coefficient `b = -⟪N_x,X_x⟫`. -/
noncomputable def normalGraphChartShapeB (X : ℂ → Fin 3 → ℝ) (z : ℂ) : ℝ :=
  -(planePartial 1 (harmonicChartNormal X) z ⬝ᵥ planePartial 1 X z)

/-- The Weingarten-frame coefficient `c = -⟪N_x,X_y⟫`. -/
noncomputable def normalGraphChartShapeC (X : ℂ → Fin 3 → ℝ) (z : ℂ) : ℝ :=
  -(planePartial 1 (harmonicChartNormal X) z ⬝ᵥ planePartial I X z)

/-- All inner products needed for a normal graph, from the Weingarten frame. -/
theorem normal_graph_frame_products {A B n nx ny YA YB : Fin 3 → ℝ} {g b c u ux uy : ℝ}
    (frame : ConformalNormalFrame A B n nx ny g b c)
    (hYA : YA=A+(u • nx+ux • n)) (hYB : YB=B+(u • ny+uy • n)) :
    YA ⬝ᵥ YA=normalGraphE g b c u ux uy ∧ YA ⬝ᵥ YB=normalGraphF g b c u ux uy ∧
    YB ⬝ᵥ YB=normalGraphG g b c u ux uy ∧ n ⬝ᵥ YA=ux ∧ n ⬝ᵥ YB=uy ∧
    nx ⬝ᵥ YA=-b+u*((b^2+c^2)/g) ∧ nx ⬝ᵥ YB=-c ∧ ny ⬝ᵥ YA=-c ∧
    ny ⬝ᵥ YB=b+u*((b^2+c^2)/g) := by
  obtain ⟨_,aa,bb,ab,nn,na,nb,nnx,nny,nxnx,nyny,nxny,nxa,nxb,nya,nyb⟩ := frame
  have an : A ⬝ᵥ n=0 := (dotProduct_comm A n).trans na
  have bn : B ⬝ᵥ n=0 := (dotProduct_comm B n).trans nb
  have nxn : nx ⬝ᵥ n=0 := (dotProduct_comm nx n).trans nnx
  have nyn : ny ⬝ᵥ n=0 := (dotProduct_comm ny n).trans nny
  have nynx : ny ⬝ᵥ nx=0 := (dotProduct_comm ny nx).trans nxny
  have anx : A ⬝ᵥ nx=-b := (dotProduct_comm A nx).trans nxa
  have aNy : A ⬝ᵥ ny=-c := (dotProduct_comm A ny).trans nya
  have bNy : B ⬝ᵥ ny=b := (dotProduct_comm B ny).trans nyb
  subst hYA hYB
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    simp only [normalGraphE,normalGraphF,normalGraphG,dotProduct_add,add_dotProduct,
      dotProduct_smul,smul_dotProduct,smul_eq_mul,aa,bb,ab,nn,na,nb,an,bn,nnx,nny,nxn,nyn,
      nxnx,nyny,nxny,nynx,nxa,nxb,nya,nyb,anx,aNy,bNy] <;> ring

/-- The first-variation density of a normal graph along a normal variation,
written in the frame. -/
theorem normal_graph_variation_density {A B n nx ny YA YB : Fin 3 → ℝ} {g b c u ux uy : ℝ}
    (frame : ConformalNormalFrame A B n nx ny g b c)
    (hYA : YA=A+(u • nx+ux • n)) (hYB : YB=B+(u • ny+uy • n)) (φ φx φy : ℝ) :
    (φ • nx+φx • n) ⬝ᵥ ((Real.sqrt ((YA ⬝ᵥ YA)*(YB ⬝ᵥ YB)-(YA ⬝ᵥ YB)^2))⁻¹ •
        ((YB ⬝ᵥ YB) • YA-(YA ⬝ᵥ YB) • YB))+
      (φ • ny+φy • n) ⬝ᵥ ((Real.sqrt ((YA ⬝ᵥ YA)*(YB ⬝ᵥ YB)-(YA ⬝ᵥ YB)^2))⁻¹ •
        ((YA ⬝ᵥ YA) • YB-(YA ⬝ᵥ YB) • YA))=
    φx*normalGraphFluxX g b c u ux uy+φy*normalGraphFluxY g b c u ux uy+
      φ*normalGraphSource g b c u ux uy := by
  obtain ⟨EE,EF,GG,nA,nB,xA,xB,yA,yB⟩ := normal_graph_frame_products frame hYA hYB
  simp only [add_dotProduct,smul_dotProduct,dotProduct_smul,dotProduct_sub,smul_eq_mul,
    nA,nB,xA,xB,yA,yB,EE,EF,GG]
  unfold normalGraphFluxX normalGraphFluxY normalGraphSource normalGraphArea
  ring

/-- A vector function smooth on an open set and vanishing off a closed
subset is smooth everywhere. -/
theorem vector_contDiff_of_contDiffOn_of_zero_off {f : ℂ → Fin 3 → ℝ} {N K : Set ℂ}
    (openN : IsOpen N) (closedK : IsClosed K) (sub : K ⊆ N) (smooth : ContDiffOn ℝ ∞ f N)
    (zero : ∀ z ∉ K,f z=0) : ContDiff ℝ ∞ f := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z∈N
  · exact smooth.contDiffAt (openN.mem_nhds hz)
  · have germ : f =ᶠ[𝓝 z] fun _ => (0:Fin 3 → ℝ) := by
      filter_upwards [closedK.isOpen_compl.mem_nhds (fun h => hz (sub h))] with y hy
      exact zero y hy
    exact contDiffAt_const.congr_of_eventuallyEq germ

/-- The weak minimal-graph equation. If the normal graph `X + uN` over a
regular harmonic conformal chart is regular and minimal on an open set,
then for every test function supported there
`∫ φ_x·M₁(∇u) + φ_y·M₂(∇u) + φ·s = 0`, with the explicit coefficients
`normalGraphFluxX`, `normalGraphFluxY`, `normalGraphSource` evaluated on
the chart scalars `g,b,c` and on `u,u_x,u_y`. -/
theorem normal_graph_minimal_weak_equation {X : ℂ → Fin 3 → ℝ} {u : ℂ → ℝ} {Ω : Set ℂ}
    (openΩ : IsOpen Ω) (harmonic : ∀ z∈Ω,∀ j,HarmonicAt (fun w => X w j) z)
    (conformal : ∀ z∈Ω,ConformalCoordinateDerivatives X z)
    (regularX : ∀ z∈Ω,Function.Injective (fderiv ℝ X z))
    (smoothU : ContDiffOn ℝ ∞ u Ω)
    (regularY : ∀ z∈Ω,0< coordinateGram (fun w => X w+u w • harmonicChartNormal X w) z)
    (minimal : ∀ z∈Ω,
      coordinateMeanCurvature (fun w => X w+u w • harmonicChartNormal X w) z=0)
    {φ : ℂ → ℝ} (smoothφ : ContDiff ℝ ∞ φ) (compactφ : HasCompactSupport φ)
    (supportφ : tsupport φ ⊆ Ω) :
    (∫ z,fderiv ℝ φ z 1*normalGraphFluxX (normalGraphChartMetric X z) (normalGraphChartShapeB X z)
        (normalGraphChartShapeC X z) (u z) (fderiv ℝ u z 1) (fderiv ℝ u z I)+
      fderiv ℝ φ z I*normalGraphFluxY (normalGraphChartMetric X z) (normalGraphChartShapeB X z)
        (normalGraphChartShapeC X z) (u z) (fderiv ℝ u z 1) (fderiv ℝ u z I)+
      φ z*normalGraphSource (normalGraphChartMetric X z) (normalGraphChartShapeB X z)
        (normalGraphChartShapeC X z) (u z) (fderiv ℝ u z 1) (fderiv ℝ u z I))=0 := by
  have hreg (z : ℂ) (hz : z∈Ω) : ∀ᶠ w in 𝓝 z,(∀ j,HarmonicAt (fun p => X p j) w) ∧
      ConformalCoordinateDerivatives X w ∧ Function.Injective (fderiv ℝ X w) := by
    filter_upwards [openΩ.mem_nhds hz] with w hw
    exact ⟨harmonic w hw,conformal w hw,regularX w hw⟩
  have analyticX (z : ℂ) (hz : z∈Ω) : AnalyticAt ℝ X z :=
    analyticAt_pi_iff.mpr fun j => _root_.HarmonicAt.analyticAt (harmonic z hz j)
  have normalData (z : ℂ) (hz : z∈Ω) :=
    harmonicChartNormal_data (analyticX z hz) (conformal z hz) (regularX z hz)
  have smoothX : ContDiffOn ℝ ∞ X Ω := fun z hz => (analyticX z hz).contDiffAt.contDiffWithinAt
  have smoothN : ContDiffOn ℝ ∞ (harmonicChartNormal X) Ω :=
    fun z hz => (normalData z hz).1.contDiffAt.contDiffWithinAt
  have smoothY : ContDiffOn ℝ ∞ (fun w => X w+u w • harmonicChartNormal X w) Ω :=
    smoothX.add (smoothU.smul smoothN)
  have zeroφ (z : ℂ) (hz : z∉tsupport φ) : φ z=0 := image_eq_zero_of_notMem_tsupport hz
  have smoothW : ContDiff ℝ ∞ (fun w => φ w • harmonicChartNormal X w) :=
    vector_contDiff_of_contDiffOn_of_zero_off openΩ (isClosed_tsupport φ) supportφ
      (smoothφ.contDiffOn.smul smoothN) (fun z hz => by simp [zeroφ z hz])
  have compactW : HasCompactSupport (fun w => φ w • harmonicChartNormal X w) :=
    HasCompactSupport.intro compactφ (fun z hz => by simp [zeroφ z hz])
  have supportW : tsupport (fun w => φ w • harmonicChartNormal X w) ⊆ Ω := by
    refine (closure_minimal ?_ (isClosed_tsupport φ)).trans supportφ
    intro z hz
    by_contra outside
    exact hz (by simp [zeroφ z outside])
  have variation := minimal_coordinate_first_variation openΩ smoothY regularY minimal smoothW
    compactW supportW
  rw [←variation]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z∈Ω
  · have frame := harmonic_chart_weingarten_frame (hreg z hz)
    have nhds : Ω ∈ 𝓝 z := openΩ.mem_nhds hz
    have dX : DifferentiableAt ℝ X z := (analyticX z hz).differentiableAt
    have dN : DifferentiableAt ℝ (harmonicChartNormal X) z := (normalData z hz).1.differentiableAt
    have du : DifferentiableAt ℝ u z := (smoothU.contDiffAt nhds).differentiableAt (by simp)
    have dφ : DifferentiableAt ℝ φ z := smoothφ.differentiable (by simp) z
    have derivY (v : ℂ) : fderiv ℝ (fun w => X w+u w • harmonicChartNormal X w) z v=
        planePartial v X z+(u z • planePartial v (harmonicChartNormal X) z+
          fderiv ℝ u z v • harmonicChartNormal X z) := by
      have has : HasFDerivAt (fun w => X w+u w • harmonicChartNormal X w) _ z :=
        dX.hasFDerivAt.add (du.hasFDerivAt.smul dN.hasFDerivAt)
      rw [has.fderiv]
      rfl
    have derivW (v : ℂ) : fderiv ℝ (fun w => φ w • harmonicChartNormal X w) z v=
        φ z • planePartial v (harmonicChartNormal X) z+fderiv ℝ φ z v • harmonicChartNormal X z := by
      have has : HasFDerivAt (fun w => φ w • harmonicChartNormal X w) _ z :=
        dφ.hasFDerivAt.smul dN.hasFDerivAt
      rw [has.fderiv]
      rfl
    have density := normal_graph_variation_density frame (derivY 1) (derivY I) (φ z)
      (fderiv ℝ φ z 1) (fderiv ℝ φ z I)
    rw [derivW 1,derivW I]
    exact density.symm
  · have outside : z∉tsupport φ := fun h => hz (supportφ h)
    have germ := notMem_tsupport_iff_eventuallyEq.mp outside
    have zeroDφ : fderiv ℝ φ z=0 := by simpa using germ.fderiv_eq
    have germW : (fun w => φ w • harmonicChartNormal X w) =ᶠ[𝓝 z] fun _ => (0:Fin 3 → ℝ) := by
      filter_upwards [germ] with y hy
      rw [hy]
      simp
    have zeroDW : fderiv ℝ (fun w => φ w • harmonicChartNormal X w) z=0 := by
      simpa using germW.fderiv_eq
    rw [zeroDφ,zeroDW,zeroφ z outside]
    simp

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.normal_graph_frame_products
#print axioms TwoAxisHelicoid.normal_graph_variation_density
#print axioms TwoAxisHelicoid.normal_graph_minimal_weak_equation
