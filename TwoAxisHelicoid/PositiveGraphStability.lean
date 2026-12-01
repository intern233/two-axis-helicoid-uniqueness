import TwoAxisHelicoid.NormalGraphEquationBounds
import TwoAxisHelicoid.PlanarPositiveSupersolution

/-!
A positive solution of the minimal-graph equation makes the chart
surface `1/2`-stable (CM II Lemma 2.6 style).

If `X + uN` is minimal over a regular harmonic conformal chart, `u > 0`
and `|u||A| + |∇u| ≤ 1/100` on `Ω`, testing the divergence-form equation
with `φ²/u` (the logarithmic Barta argument for `w = log u`) gives
`∫ |∇φ|² ≥ ½ ∫ P φ²` for every test function supported in `Ω`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter MeasureTheory Matrix InnerProductSpace
open scoped Topology ContDiff

/-- `2φpaw ≤ 3ε(φ²w²+p²)` when `|a| ≤ 3ε`. -/
theorem graph_cross_term_le {a ε φ p w : ℝ} (h : |a|≤3*ε) :
    2*φ*p*a*w≤3*ε*(φ^2*w^2+p^2) := by
  have young := two_mul_le_add_sq |φ*w| |p|
  rw [sq_abs,sq_abs,mul_pow] at young
  have nonneg : 0≤2*|φ*w| *|p| := by positivity
  calc 2*φ*p*a*w≤|2*φ*p*a*w| := le_abs_self _
    _=|a| *(2*|φ*w| *|p|) := by
      rw [show 2*φ*p*a*w=a*(2*(φ*w)*p) by ring,abs_mul,abs_mul,abs_mul,
        abs_of_pos (by norm_num : (0:ℝ)<2)]
    _≤3*ε*(φ^2*w^2+p^2) := mul_le_mul h young nonneg (by linarith [abs_nonneg a])

/-- The pointwise logarithmic Barta inequality for the divergence-form
minimal-graph equation. -/
theorem positive_graph_barta_pointwise {ε s κ a11 a12 a22 β1 β2 φ p1 p2 w1 w2 : ℝ}
    (hε : 0≤ε) (hε' : ε≤1/100)
    (h11 : |a11|≤3*ε) (h12 : |a12|≤3*ε) (h22 : |a22|≤3*ε) (hκ : |κ|≤ε)
    (hβ1 : |β1|≤ s*ε) (hβ2 : |β2|≤ s*ε) :
    2*φ*(p1*((1+a11)*w1+a12*w2)+p2*(a12*w1+(1+a22)*w2))-
        φ^2*(w1*((1+a11)*w1+a12*w2)+w2*(a12*w1+(1+a22)*w2))+
        φ^2*(β1*w1+β2*w2-(1-κ)*s^2)≤
      5/4*(p1^2+p2^2)-5/8*s^2*φ^2 := by
  -- the main Young inequalities
  have y1 : 2*φ*p1*w1≤17/20*(φ^2*w1^2)+20/17*p1^2 := by
    nlinarith [sq_nonneg (17/20*φ*w1-p1)]
  have y2 : 2*φ*p2*w2≤17/20*(φ^2*w2^2)+20/17*p2^2 := by
    nlinarith [sq_nonneg (17/20*φ*w2-p2)]
  -- the four coefficient cross terms
  have c11 := graph_cross_term_le (φ := φ) (p := p1) (w := w1) h11
  have c12 := graph_cross_term_le (φ := φ) (p := p1) (w := w2) h12
  have c21 := graph_cross_term_le (φ := φ) (p := p2) (w := w1) h12
  have c22 := graph_cross_term_le (φ := φ) (p := p2) (w := w2) h22
  -- the quadratic form in w
  have neg12 : |-a12|≤3*ε := by rwa [abs_neg]
  have q12 := graph_cross_term_le (φ := 1) (p := w1) (w := w2) neg12
  have lower11 : -(3*ε)*w1^2≤ a11*w1^2 :=
    mul_le_mul_of_nonneg_right (abs_le.mp h11).1 (sq_nonneg w1)
  have lower22 : -(3*ε)*w2^2≤ a22*w2^2 :=
    mul_le_mul_of_nonneg_right (abs_le.mp h22).1 (sq_nonneg w2)
  have form : (1-6*ε)*(w1^2+w2^2)≤ w1*((1+a11)*w1+a12*w2)+w2*(a12*w1+(1+a22)*w2) := by
    linarith [lower11,lower22,q12]
  have formφ := mul_le_mul_of_nonneg_left form (sq_nonneg φ)
  -- the drift
  have drift (β w : ℝ) (hβ : |β|≤ s*ε) : β*w≤ s^2/8+2*ε^2*w^2 := by
    have step : β*w≤ s*ε*|w| :=
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hβ (abs_nonneg w))
    have amgm : s*ε*|w|≤ s^2/8+2*ε^2*w^2 := by
      have key : s*ε*|w|≤ s^2/8+2*ε^2*|w|^2 := by nlinarith [sq_nonneg (s/2-2*ε*|w|)]
      rwa [sq_abs] at key
    linarith
  have driftSum : β1*w1+β2*w2≤ s^2/4+2*ε^2*(w1^2+w2^2) := by
    linarith [drift β1 w1 hβ1,drift β2 w2 hβ2]
  have potential : -(1-κ)*s^2≤-(1-ε)*s^2 := by
    have : κ≤ε := (abs_le.mp hκ).2
    have := mul_nonneg (sub_nonneg.mpr this) (sq_nonneg s)
    linarith
  have driftφ := mul_le_mul_of_nonneg_left (add_le_add driftSum potential) (sq_nonneg φ)
  -- smallness of ε in the products
  have W0 : 0≤φ^2*(w1^2+w2^2) := by positivity
  have P0 : 0≤ p1^2+p2^2 := by positivity
  have S0 : 0≤ s^2*φ^2 := by positivity
  have eW : ε*(φ^2*(w1^2+w2^2))≤1/100*(φ^2*(w1^2+w2^2)) := mul_le_mul_of_nonneg_right hε' W0
  have eeW : ε^2*(φ^2*(w1^2+w2^2))≤1/10000*(φ^2*(w1^2+w2^2)) := by
    have : ε^2≤1/10000 := by nlinarith
    exact mul_le_mul_of_nonneg_right this W0
  have eP : ε*(p1^2+p2^2)≤1/100*(p1^2+p2^2) := mul_le_mul_of_nonneg_right hε' P0
  have eS : ε*(s^2*φ^2)≤1/100*(s^2*φ^2) := mul_le_mul_of_nonneg_right hε' S0
  linarith [y1,y2,c11,c12,c21,c22,formφ,driftφ,eW,eeW,eP,eS,W0,P0,S0]

/-- Continuity of the chart coefficients of the minimal-graph equation. -/
theorem normal_graph_coefficients_continuousOn {g b c u ux uy : ℂ → ℝ} {Ω : Set ℂ}
    (hg : ContinuousOn g Ω) (hb : ContinuousOn b Ω) (hc : ContinuousOn c Ω)
    (hu : ContinuousOn u Ω) (hx : ContinuousOn ux Ω) (hy : ContinuousOn uy Ω)
    (gpos : ∀ z∈Ω,0< g z) (area : ∀ z∈Ω,0< normalGraphArea (g z) (b z) (c z) (u z) (ux z) (uy z)) :
    ContinuousOn (fun z => normalGraphCoeffXX (g z) (b z) (c z) (u z) (ux z) (uy z)) Ω ∧
    ContinuousOn (fun z => normalGraphCoeffXY (g z) (b z) (c z) (u z) (ux z) (uy z)) Ω ∧
    ContinuousOn (fun z => normalGraphCoeffYY (g z) (b z) (c z) (u z) (ux z) (uy z)) Ω ∧
    ContinuousOn (fun z => normalGraphDriftX (g z) (b z) (c z) (u z) (ux z) (uy z)) Ω ∧
    ContinuousOn (fun z => normalGraphDriftY (g z) (b z) (c z) (u z) (ux z) (uy z)) Ω ∧
    ContinuousOn (fun z => normalGraphPotentialError (g z) (b z) (c z) (u z) (ux z) (uy z)) Ω := by
  have gne : ∀ z∈Ω,g z≠0 := fun z hz => (gpos z hz).ne'
  have ane : ∀ z∈Ω,normalGraphArea (g z) (b z) (c z) (u z) (ux z) (uy z)≠0 :=
    fun z hz => (area z hz).ne'
  have shape : ContinuousOn (fun z => (b z^2+c z^2)/g z) Ω := ((hb.pow 2).add (hc.pow 2)).div hg gne
  have hE : ContinuousOn (fun z => normalGraphE (g z) (b z) (c z) (u z) (ux z) (uy z)) Ω :=
    ((hg.sub ((continuousOn_const.mul hu).mul hb)).add ((hu.pow 2).mul shape)).add (hx.pow 2)
  have hF : ContinuousOn (fun z => normalGraphF (g z) (b z) (c z) (u z) (ux z) (uy z)) Ω :=
    ((continuousOn_const.mul hu).mul hc).add (hx.mul hy)
  have hG : ContinuousOn (fun z => normalGraphG (g z) (b z) (c z) (u z) (ux z) (uy z)) Ω :=
    ((hg.add ((continuousOn_const.mul hu).mul hb)).add ((hu.pow 2).mul shape)).add (hy.pow 2)
  have hA : ContinuousOn (fun z => normalGraphArea (g z) (b z) (c z) (u z) (ux z) (uy z)) Ω :=
    ((hE.mul hG).sub (hF.pow 2)).sqrt
  exact ⟨(hG.div hA ane).sub continuousOn_const,(hF.div hA ane).neg,
    (hE.div hA ane).sub continuousOn_const,((hb.mul hx).add (hc.mul hy)).div hA ane,
    ((hc.mul hx).sub (hb.mul hy)).div hA ane,
    (continuousOn_const.sub ((hg.sub ((hu.pow 2).mul shape)).div hA ane)).add
      (((hx.pow 2).add (hy.pow 2)).div (continuousOn_const.mul hA)
        (fun z hz => mul_ne_zero two_ne_zero (ane z hz)))⟩

/-- **A positive solution of the minimal-graph equation gives `½`-stability**
(CM II Lemma 2.6 style). If `X + uN` is minimal over a regular harmonic
conformal chart on `Ω`, `u > 0` and `|u||A|+|∇u| ≤ 1/100` there, then every
test function supported in `Ω` satisfies `∫ |∇φ|² ≥ ½ ∫ P φ²`. -/
theorem positive_normal_graph_half_stable {X : ℂ → Fin 3 → ℝ} {u : ℂ → ℝ} {Ω : Set ℂ}
    (openΩ : IsOpen Ω) (harmonic : ∀ z∈Ω,∀ j,HarmonicAt (fun w => X w j) z)
    (conformal : ∀ z∈Ω,ConformalCoordinateDerivatives X z)
    (regularX : ∀ z∈Ω,Function.Injective (fderiv ℝ X z))
    (smoothU : ContDiffOn ℝ ∞ u Ω) (positiveU : ∀ z∈Ω,0< u z)
    (small : ∀ z∈Ω,|u z| * Real.sqrt (jacobiPotentialDensity X z/normalGraphChartMetric X z)+
      Real.sqrt (((fderiv ℝ u z 1)^2+(fderiv ℝ u z I)^2)/normalGraphChartMetric X z)≤1/100)
    (minimal : ∀ z∈Ω,
      coordinateMeanCurvature (fun w => X w+u w • harmonicChartNormal X w) z=0)
    {φ : ℂ → ℝ} (smoothφ : ContDiff ℝ ∞ φ) (compactφ : HasCompactSupport φ)
    (supportφ : tsupport φ ⊆ Ω) :
    0≤∫ z,(fderiv ℝ φ z 1)^2+(fderiv ℝ φ z I)^2-1/2*jacobiPotentialDensity X z*φ z^2 := by
  have hreg (z : ℂ) (hz : z∈Ω) : ∀ᶠ w in 𝓝 z,(∀ j,HarmonicAt (fun p => X p j) w) ∧
      ConformalCoordinateDerivatives X w ∧ Function.Injective (fderiv ℝ X w) := by
    filter_upwards [openΩ.mem_nhds hz] with w hw
    exact ⟨harmonic w hw,conformal w hw,regularX w hw⟩
  have analyticX (z : ℂ) (hz : z∈Ω) : AnalyticAt ℝ X z :=
    analyticAt_pi_iff.mpr fun j => _root_.HarmonicAt.analyticAt (harmonic z hz j)
  have smoothX : ContDiffOn ℝ ∞ X Ω := fun z hz => (analyticX z hz).contDiffAt.contDiffWithinAt
  have smoothN : ContDiffOn ℝ ∞ (harmonicChartNormal X) Ω := fun z hz =>
    (harmonicChartNormal_data (analyticX z hz) (conformal z hz) (regularX z hz)).1.contDiffAt
      |>.contDiffWithinAt
  have partialC {f : ℂ → Fin 3 → ℝ} (hf : ContDiffOn ℝ ∞ f Ω) (v : ℂ) :
      ContinuousOn (fun z => planePartial v f z) Ω :=
    (hf.continuousOn_fderiv_of_isOpen openΩ (by simp)).clm_apply continuousOn_const
  have dotC {f h : ℂ → Fin 3 → ℝ} (hf : ContinuousOn f Ω) (hh : ContinuousOn h Ω) :
      ContinuousOn (fun z => f z ⬝ᵥ h z) Ω := by
    have sum : ContinuousOn (fun z => ∑ i,f z i*h z i) Ω :=
      continuousOn_finsetSum _ fun i _ =>
        ((continuous_apply i).comp_continuousOn hf).mul ((continuous_apply i).comp_continuousOn hh)
    exact sum
  have contG : ContinuousOn (normalGraphChartMetric X) Ω := dotC (partialC smoothX 1) (partialC smoothX 1)
  have contB : ContinuousOn (normalGraphChartShapeB X) Ω :=
    (dotC (partialC smoothN 1) (partialC smoothX 1)).neg
  have contC : ContinuousOn (normalGraphChartShapeC X) Ω :=
    (dotC (partialC smoothN 1) (partialC smoothX I)).neg
  have contU : ContinuousOn u Ω := smoothU.continuousOn
  have derivU (v : ℂ) : ContinuousOn (fun z => fderiv ℝ u z v) Ω :=
    (smoothU.continuousOn_fderiv_of_isOpen openΩ (by simp)).clm_apply continuousOn_const
  have gpos (z : ℂ) (hz : z∈Ω) : 0< normalGraphChartMetric X z :=
    (harmonic_chart_weingarten_frame (hreg z hz)).metric_pos
  have potential (z : ℂ) (hz : z∈Ω) := jacobiPotentialDensity_weingarten (hreg z hz)
  have contP : ContinuousOn (jacobiPotentialDensity X) Ω :=
    ((continuousOn_const.mul ((contB.pow 2).add (contC.pow 2))).div contG
      (fun z hz => (gpos z hz).ne')).congr (fun z hz => potential z hz)
  have bounds (z : ℂ) (hz : z∈Ω) := normal_graph_chart_coefficient_bounds (hreg z hz) (small z hz)
  obtain ⟨cXX,cXY,cYY,cDX,cDY,cK⟩ := normal_graph_coefficients_continuousOn contG contB contC
    contU (derivU 1) (derivU I) gpos (fun z hz => (bounds z hz).1)
  -- the test function φ²/u
  have zeroφ (z : ℂ) (hz : z∉tsupport φ) : φ z=0 := image_eq_zero_of_notMem_tsupport hz
  let η : ℂ → ℝ := fun z => φ z^2*(u z)⁻¹
  have zeroη (z : ℂ) (hz : z∉tsupport φ) : η z=0 := by simp [η,zeroφ z hz]
  have smoothη : ContDiff ℝ ∞ η :=
    contDiff_of_contDiffOn_of_zero_off openΩ (isClosed_tsupport φ) supportφ
      ((smoothφ.contDiffOn.pow 2).mul (smoothU.inv fun z hz => (positiveU z hz).ne')) zeroη
  have compactη : HasCompactSupport η := HasCompactSupport.intro compactφ zeroη
  have supportη : tsupport η ⊆ Ω := by
    refine (closure_minimal ?_ (isClosed_tsupport φ)).trans supportφ
    intro z hz
    by_contra outside
    exact hz (zeroη z outside)
  have weak := normal_graph_minimal_divergence_form openΩ harmonic conformal regularX smoothU
    small minimal smoothη compactη supportη
  set R : ℂ → ℝ := fun z => 5/4*((fderiv ℝ φ z 1)^2+(fderiv ℝ φ z I)^2)-
    5/8*(jacobiPotentialDensity X z*φ z^2) with hR
  have zeroDφ (z : ℂ) (hz : z∉tsupport φ) : fderiv ℝ φ z=0 := by
    simpa using (notMem_tsupport_iff_eventuallyEq.mp hz).fderiv_eq
  have zeroDη (z : ℂ) (hz : z∉tsupport φ) : fderiv ℝ η z=0 := by
    have germ : η =ᶠ[𝓝 z] fun _ => (0:ℝ) := by
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hz] with y hy
      exact zeroη y hy
    simpa using germ.fderiv_eq
  have dφC (v : ℂ) : Continuous (fun z => fderiv ℝ φ z v) :=
    (smoothφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have dηC (v : ℂ) : Continuous (fun z => fderiv ℝ η z v) :=
    (smoothη.continuous_fderiv (by simp)).clm_apply continuous_const
  have integrableR : Integrable R :=
    integrable_of_continuousOn_of_zero_off openΩ compactφ supportφ
      ((continuousOn_const.mul (((dφC 1).pow 2).add ((dφC I).pow 2)).continuousOn).sub
        (continuousOn_const.mul (contP.mul (smoothφ.continuous.pow 2).continuousOn)))
      (fun z hz => by simp [R,zeroφ z hz,zeroDφ z hz])
  refine le_of_le_of_eq ?_ (integral_congr_ae (Eventually.of_forall
    (fun z => (by ring : 4/5*R z=(fderiv ℝ φ z 1)^2+(fderiv ℝ φ z I)^2-
      1/2*jacobiPotentialDensity X z*φ z^2))))
  rw [integral_const_mul]
  apply mul_nonneg (by norm_num)
  rw [←weak]
  apply integral_mono ?_ integrableR ?_
  · apply integrable_of_continuousOn_of_zero_off openΩ compactη supportη
    · exact (((dηC 1).continuousOn.mul (((continuousOn_const.add cXX).mul (derivU 1)).add
          (cXY.mul (derivU I)))).add ((dηC I).continuousOn.mul ((cXY.mul (derivU 1)).add
          ((continuousOn_const.add cYY).mul (derivU I))))).add (smoothη.continuous.continuousOn.mul
          (((contP.neg.mul contU).add ((cDX.mul (derivU 1)).add (cDY.mul (derivU I)))).add
            ((cK.mul contP).mul contU)))
    · intro z hz
      have e0 : η z=0 := image_eq_zero_of_notMem_tsupport hz
      have d0 : fderiv ℝ η z=0 := by
        simpa using (notMem_tsupport_iff_eventuallyEq.mp hz).fderiv_eq
      simp [e0,d0]
  · intro z
    dsimp only
    by_cases hz : z∈Ω
    · have hu : 0< u z := positiveU z hz
      have huD : DifferentiableAt ℝ u z :=
        (smoothU.contDiffAt (openΩ.mem_nhds hz)).differentiableAt (by simp)
      have hφD : DifferentiableAt ℝ φ z := smoothφ.differentiable (by simp) z
      have has : HasFDerivAt (fun y => φ y^2*(u y)⁻¹) _ z :=
        (hφD.hasFDerivAt.pow 2).mul ((hasFDerivAt_inv hu.ne').comp z huD.hasFDerivAt)
      have dη (v : ℂ) : fderiv ℝ η z v=
          φ z^2*(-((u z^2)⁻¹*fderiv ℝ u z v))+(u z)⁻¹*(2*φ z*fderiv ℝ φ z v) := by
        show fderiv ℝ (fun y => φ y^2*(u y)⁻¹) z v=_
        rw [has.fderiv]
        simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul,nsmul_eq_mul,
          ContinuousLinearMap.comp_apply,ContinuousLinearMap.toSpanSingleton_apply]
        ring
      obtain ⟨_,bXX,bXY,bYY,bK,bDX,bDY⟩ := bounds z hz
      have Pnonneg : 0≤ jacobiPotentialDensity X z := by
        rw [potential z hz]
        have := gpos z hz
        positivity
      have hsP : Real.sqrt (jacobiPotentialDensity X z)^2=jacobiPotentialDensity X z :=
        Real.sq_sqrt Pnonneg
      have εnonneg : 0≤|u z| * Real.sqrt (jacobiPotentialDensity X z/normalGraphChartMetric X z)+
          Real.sqrt (((fderiv ℝ u z 1)^2+(fderiv ℝ u z I)^2)/normalGraphChartMetric X z) := by
        positivity
      have gradSmall : Real.sqrt (((fderiv ℝ u z 1)^2+(fderiv ℝ u z I)^2)/normalGraphChartMetric X z)≤
          |u z| * Real.sqrt (jacobiPotentialDensity X z/normalGraphChartMetric X z)+
          Real.sqrt (((fderiv ℝ u z 1)^2+(fderiv ℝ u z I)^2)/normalGraphChartMetric X z) := by
        have : 0≤|u z| * Real.sqrt (jacobiPotentialDensity X z/normalGraphChartMetric X z) := by
          positivity
        linarith
      have driftScale : Real.sqrt (jacobiPotentialDensity X z/normalGraphChartMetric X z)*
          Real.sqrt ((fderiv ℝ u z 1)^2+(fderiv ℝ u z I)^2)=
          Real.sqrt (jacobiPotentialDensity X z)*
            Real.sqrt (((fderiv ℝ u z 1)^2+(fderiv ℝ u z I)^2)/normalGraphChartMetric X z) := by
        rw [Real.sqrt_div' _ (gpos z hz).le,Real.sqrt_div' _ (gpos z hz).le]
        ring
      have driftBound (β : ℝ) (hβ : |β|≤ Real.sqrt (jacobiPotentialDensity X z/
          normalGraphChartMetric X z)*Real.sqrt ((fderiv ℝ u z 1)^2+(fderiv ℝ u z I)^2)) :
          |β|≤ Real.sqrt (jacobiPotentialDensity X z)*(|u z| * Real.sqrt (jacobiPotentialDensity X z/
            normalGraphChartMetric X z)+Real.sqrt (((fderiv ℝ u z 1)^2+(fderiv ℝ u z I)^2)/
              normalGraphChartMetric X z)) := by
        rw [driftScale] at hβ
        exact hβ.trans (mul_le_mul_of_nonneg_left gradSmall (Real.sqrt_nonneg _))
      have barta := positive_graph_barta_pointwise εnonneg (small z hz) bXX bXY bYY bK
        (driftBound _ bDX) (driftBound _ bDY) (φ := φ z) (p1 := fderiv ℝ φ z 1)
        (p2 := fderiv ℝ φ z I) (w1 := fderiv ℝ u z 1/u z) (w2 := fderiv ℝ u z I/u z)
      rw [hsP] at barta
      refine le_of_eq_of_le ?_ (barta.trans_eq (by simp only [R]; ring))
      rw [dη 1,dη I]
      simp only [η]
      field_simp
      ring
    · have outside : z∉tsupport φ := fun h => hz (supportφ h)
      simp [R,zeroφ z outside,zeroDφ z outside,zeroDη z outside,zeroη z outside]

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.graph_cross_term_le
#print axioms TwoAxisHelicoid.positive_graph_barta_pointwise
#print axioms TwoAxisHelicoid.normal_graph_coefficients_continuousOn
#print axioms TwoAxisHelicoid.positive_normal_graph_half_stable
