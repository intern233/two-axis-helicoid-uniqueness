import TwoAxisHelicoid.SublinearGrowthCutoff
import TwoAxisHelicoid.LogarithmicGraphRegularity
import TwoAxisHelicoid.PlanarMetricEnergy

/-!
Colding–Minicozzi I, Corollary II.2.6: transplanting the logarithmic
cutoff of Lemma II.2.1 to a multivalued graph.

A multivalued graph over an annulus is written in log-polar coordinates
as `logarithmicGraph u`, `z = log ρ + iθ ↦ (ρ cos θ, ρ sin θ, u z)`. Its
Euclidean metric on the `z`-plane is `logGraphMetric u`,
`e^{2 Re z} ⟪v,w⟫ + du(v) du(w)`, which is the actual pullback metric of
the spatial graph. If the gradient of `u` (for the flat metric of `P`) is
at most `τ`, the Dirichlet energy of a function for the graph metric is at
most `1 + τ²` times its flat energy in log-polar coordinates. With Lemma
II.2.1 this gives, for every `ε₀ > 0` and `τ`, a number of sheets `N` and a
cutoff of graph energy at most `ε₀` that equals one on
`Σ^{-π,3π}_{R/2,5R/2}` and is supported inside the `N`-valued graph.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Filter MeasureTheory Metric Complex Matrix
open scoped Topology ContDiff RealInnerProductSpace BigOperators

local instance sublinearGraphCLMNormedAddCommGroup : NormedAddCommGroup (ℂ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
local instance sublinearGraphCLMNormedSpace : NormedSpace ℝ (ℂ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
local instance sublinearGraphBilinNormedAddCommGroup : NormedAddCommGroup (ℂ →L[ℝ] ℂ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
local instance sublinearGraphBilinNormedSpace : NormedSpace ℝ (ℂ →L[ℝ] ℂ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace

/-- The flat inner product of the log-polar plane, as a bilinear map (the
pattern of `TwoAxisHelicoid.radialMetricExtension`). -/
def logPolarFlatMetric : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := innerSL ℝ

theorem logPolarFlatMetric_apply (v w : ℂ) : logPolarFlatMetric v w=inner ℝ v w := rfl

/-- The Euclidean metric of the logarithmic graph of `u` on the log-polar
plane. -/
def logGraphMetric (u : ℂ → ℝ) (z : ℂ) : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  Real.exp (2*z.re) • logPolarFlatMetric+(fderiv ℝ u z).smulRight (fderiv ℝ u z)

theorem logGraphMetric_apply (u : ℂ → ℝ) (z v w : ℂ) :
    logGraphMetric u z v w=Real.exp (2*z.re)*(v.re*w.re+v.im*w.im)+
      fderiv ℝ u z v*fderiv ℝ u z w := by
  have flat : inner ℝ v w=v.re*w.re+v.im*w.im := by
    rw [Complex.inner]
    simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
    ring
  simp only [logGraphMetric,_root_.add_apply,_root_.smul_apply,
    logPolarFlatMetric_apply,ContinuousLinearMap.smulRight_apply,smul_eq_mul,flat]

theorem complex_exp_norm_sq (z : ℂ) : (exp z).re^2+(exp z).im^2=Real.exp (2*z.re) := by
  rw [Complex.exp_re,Complex.exp_im,show (2:ℝ)*z.re=z.re+z.re by ring,Real.exp_add]
  have h := Real.sin_sq_add_cos_sq z.im
  linear_combination (Real.exp z.re)^2*h

/-- The graph metric is the actual Euclidean pullback metric of the
spatial logarithmic graph. -/
theorem logGraphMetric_eq_pullback {u : ℂ → ℝ} {z : ℂ} (diff : DifferentiableAt ℝ u z)
    (v w : ℂ) :
    logGraphMetric u z v w=
      fderiv ℝ (logarithmicGraph u) z v ⬝ᵥ fderiv ℝ (logarithmicGraph u) z w := by
  rw [logGraphMetric_apply,logarithmicGraph_fderiv diff,logarithmicGraph_fderiv diff]
  simp only [dotProduct,Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
  rw [← complex_exp_norm_sq z]
  simp only [Complex.mul_re,Complex.mul_im]
  ring

/-- The Dirichlet energy for the graph metric of the logarithmic graph of
`u`; for a smooth graph this is the intrinsic Dirichlet energy of the
multivalued graph. -/
def logGraphEnergy (u φ : ℂ → ℝ) : ℝ :=
  planarMetricJacobiEnergy (logGraphMetric u) (fun _ => 0) φ

/-- The inverse-metric quadratic form in the real basis `1, I`. -/
theorem planar_coefficient_quadratic_form (b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (z : ℂ) (q : ℂ →L[ℝ] ℝ) :
    (∑ i : Fin 2,∑ j : Fin 2,planarMetricEnergyCoefficients b i j z*q (![1,I] i)*q (![1,I] j))=
      (b z I I*q 1^2-2*b z 1 I*q 1*q I+b z 1 1*q I^2)/planarMetricDeterminant b z*
        metricCartesianAreaDensity b z := by
  simp only [Fin.sum_univ_two,planarMetricEnergyCoefficients,Matrix.of_apply,
    Matrix.cons_val',Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.empty_val',Matrix.cons_val_fin_one]
  ring

/-- The graph-metric energy density is nonnegative and at most `1 + τ²`
times the flat density when the gradient of `u` is at most `τ`. -/
theorem logGraph_density_bounds (u : ℂ → ℝ) (z : ℂ) (q : ℂ →L[ℝ] ℝ) {τ : ℝ}
    (gradient : (fderiv ℝ u z 1)^2+(fderiv ℝ u z I)^2≤τ^2*Real.exp (2*z.re)) :
    0≤(∑ i : Fin 2,∑ j : Fin 2,planarMetricEnergyCoefficients (logGraphMetric u) i j z*
        q (![1,I] i)*q (![1,I] j)) ∧
      (∑ i : Fin 2,∑ j : Fin 2,planarMetricEnergyCoefficients (logGraphMetric u) i j z*
        q (![1,I] i)*q (![1,I] j))≤(1+τ^2)*(q 1^2+q I^2) := by
  rw [planar_coefficient_quadratic_form]
  unfold planarMetricDeterminant metricCartesianAreaDensity
  simp only [logGraphMetric_apply,Complex.one_re,Complex.one_im,Complex.I_re,Complex.I_im]
  set lam := Real.exp (2*z.re) with lam_def
  set p₁ := fderiv ℝ u z 1
  set p₂ := fderiv ℝ u z I
  set q₁ := q 1
  set q₂ := q I
  have positive : 0<lam := Real.exp_pos _
  have determinant : (lam*(1*1+0*0)+p₁*p₁)*(lam*(0*0+1*1)+p₂*p₂)-(lam*(1*0+0*1)+p₁*p₂)^2=
      lam*(lam+(p₁^2+p₂^2)) := by
    ring
  have numerator : (lam*(0*0+1*1)+p₂*p₂)*q₁^2-2*(lam*(1*0+0*1)+p₁*p₂)*q₁*q₂+
      (lam*(1*1+0*0)+p₁*p₁)*q₂^2=lam*(q₁^2+q₂^2)+(p₂*q₁-p₁*q₂)^2 := by
    ring
  rw [determinant,numerator]
  set D := lam*(lam+(p₁^2+p₂^2))
  have positiveD : 0<D := by positivity
  have rootPositive : 0<Real.sqrt D := Real.sqrt_pos.mpr positiveD
  have rootLower : lam≤Real.sqrt D := by
    apply Real.le_sqrt_of_sq_le
    nlinarith [sq_nonneg p₁,sq_nonneg p₂]
  have simplify : ∀ S : ℝ,S/D*Real.sqrt D=S/Real.sqrt D := by
    intro S
    rw [div_mul_eq_mul_div,div_eq_div_iff positiveD.ne' rootPositive.ne',mul_assoc,
      Real.mul_self_sqrt positiveD.le]
  rw [simplify]
  have S0 : 0≤lam*(q₁^2+q₂^2)+(p₂*q₁-p₁*q₂)^2 := by positivity
  refine ⟨div_nonneg S0 rootPositive.le,?_⟩
  have lagrange : (p₂*q₁-p₁*q₂)^2≤(p₁^2+p₂^2)*(q₁^2+q₂^2) := by
    nlinarith [sq_nonneg (p₁*q₁+p₂*q₂)]
  calc (lam*(q₁^2+q₂^2)+(p₂*q₁-p₁*q₂)^2)/Real.sqrt D
      ≤(lam*(q₁^2+q₂^2)+(p₂*q₁-p₁*q₂)^2)/lam :=
        div_le_div_of_nonneg_left S0 positive rootLower
    _≤(lam+(p₁^2+p₂^2))*(q₁^2+q₂^2)/lam := by
        apply div_le_div_of_nonneg_right _ positive.le
        nlinarith
    _≤(1+τ^2)*(q₁^2+q₂^2) := by
        rw [div_le_iff₀ positive]
        nlinarith [sq_nonneg q₁,sq_nonneg q₂]

/-- The graph-metric Dirichlet energy of a smooth compactly supported test
is at most `1 + τ²` times its flat log-polar energy, when the gradient of
`u` is at most `τ` on its support. -/
theorem logGraphEnergy_le {u φ : ℂ → ℝ} (smooth : ContDiff ℝ ∞ φ) (compact : HasCompactSupport φ)
    {τ : ℝ} (gradient : ∀ z∈tsupport φ,
      (fderiv ℝ u z 1)^2+(fderiv ℝ u z I)^2≤τ^2*Real.exp (2*z.re)) :
    logGraphEnergy u φ≤(1+τ^2)*logPolarEnergy φ := by
  unfold logGraphEnergy planarMetricJacobiEnergy coordinateQuadraticEnergy logPolarEnergy
  simp only [zero_mul,sub_zero]
  rw [← integral_const_mul]
  have continuousDerivative : Continuous (fderiv ℝ φ) :=
    smooth.continuous_fderiv (by simp)
  have flatContinuous : Continuous (fun z => (fderiv ℝ φ z 1)^2+(fderiv ℝ φ z I)^2) :=
    ((continuousDerivative.clm_apply continuous_const).pow 2).add
      ((continuousDerivative.clm_apply continuous_const).pow 2)
  have flatCompact : HasCompactSupport (fun z => (fderiv ℝ φ z 1)^2+(fderiv ℝ φ z I)^2) := by
    apply (compact.fderiv (𝕜 := ℝ)).mono
    intro z hz zero
    apply hz
    simp [zero]
  apply integral_mono_of_nonneg
  · apply Eventually.of_forall
    intro z
    by_cases inside : z∈tsupport φ
    · exact (logGraph_density_bounds u z (fderiv ℝ φ z) (gradient z inside)).1
    · have zero : fderiv ℝ φ z=0 := fderiv_of_notMem_tsupport ℝ inside
      simp [zero]
  · exact (flatContinuous.integrable_of_hasCompactSupport flatCompact).const_mul _
  · apply Eventually.of_forall
    intro z
    by_cases inside : z∈tsupport φ
    · exact (logGraph_density_bounds u z (fderiv ℝ φ z) (gradient z inside)).2
    · have zero : fderiv ℝ φ z=0 := fderiv_of_notMem_tsupport ℝ inside
      simp [zero]

/-- **Colding–Minicozzi I, Corollary II.2.6** (in log-polar coordinates).
Given `ε₀ > 0` and `τ`, there is `N` such that for every `R > 0` and every
`N`-valued graph `logarithmicGraph u` over `e^{-N} R < ρ < e^N R`,
`|θ| < πN` with gradient at most `τ`, there is a smooth cutoff
`0 ≤ φ ≤ 1` supported inside the graph, equal to one on
`Σ^{-π,3π}_{R/2,5R/2}`, whose graph Dirichlet energy is at most `ε₀`. -/
theorem cm_multivalued_graph_cutoff {ε₀ : ℝ} (positive : 0<ε₀) (τ : ℝ) :
    ∃ N : ℝ,0<N ∧ ∀ R : ℝ,0<R → ∀ u : ℂ → ℝ,
      (∀ z : ℂ,|z.re-Real.log R|<N → |z.im|<Real.pi*N →
        (fderiv ℝ u z 1)^2+(fderiv ℝ u z I)^2≤τ^2*Real.exp (2*z.re)) →
      ∃ φ : ℂ → ℝ,ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ (∀ z,0≤φ z ∧ φ z≤1) ∧
        tsupport φ⊆{z : ℂ | |z.re-Real.log R|<N ∧ |z.im|<Real.pi*N} ∧
        (∀ z : ℂ,Real.log (R/2)≤z.re → z.re≤Real.log (5*R/2) →
          -Real.pi≤z.im → z.im≤3*Real.pi → φ z=1) ∧
        logGraphEnergy u φ≤ε₀ := by
  let K := (1+τ^2)*(4*Real.pi)/ε₀
  let N := max (36/(1-Real.exp (-1/3))^2+1) (Real.exp K)
  have threshold : 36/(1-Real.exp (-1/3))^2<N :=
    lt_of_lt_of_le (lt_add_one _) (le_max_left _ _)
  have N324 := (cm_cutoff_threshold threshold).1
  have positiveN : 0<N := by linarith
  have logLarge : K≤Real.log N :=
    (Real.le_log_iff_exp_le positiveN).mpr (le_max_right _ _)
  have positiveK : 0<K := by positivity
  refine ⟨N,positiveN,?_⟩
  intro R positiveR u gradient
  obtain ⟨φ,smooth,compact,bounds,one,_,support,energy⟩ := cm_logarithmic_cutoff threshold R
  refine ⟨φ,smooth,compact,bounds,support,?_,?_⟩
  · intro z low high bottom top
    apply one z
    · have lower : Real.log (R/2)=Real.log R-Real.log 2 :=
        Real.log_div positiveR.ne' (by norm_num)
      have upper : Real.log (5*R/2)=Real.log R+Real.log (5/2) := by
        rw [mul_div_right_comm,Real.log_mul (by norm_num) positiveR.ne']
        ring
      have two : Real.log 2<1 := by
        have := Real.log_two_lt_d9
        linarith
      have five : Real.log (5/2)<1 := by
        rw [Real.log_lt_iff_lt_exp (by norm_num)]
        have := Real.exp_one_gt_d9
        linarith
      have positiveFive : 0≤Real.log (5/2) := Real.log_nonneg (by norm_num)
      rw [abs_le]
      constructor <;> linarith
    · rw [abs_le]
      constructor <;> linarith [Real.pi_pos]
  · have transplant := logGraphEnergy_le (u := u) smooth compact (τ := τ)
      (fun z hz => gradient z (support hz).1 (support hz).2)
    have logPositive : 0<Real.log N := by linarith
    calc logGraphEnergy u φ≤(1+τ^2)*logPolarEnergy φ := transplant
      _≤(1+τ^2)*(4*Real.pi/Real.log N) :=
        mul_le_mul_of_nonneg_left energy (by positivity)
      _≤ε₀ := by
        rw [← mul_div_assoc,div_le_iff₀ logPositive]
        have : (1+τ^2)*(4*Real.pi)=K*ε₀ := by
          change (1+τ^2)*(4*Real.pi)=(1+τ^2)*(4*Real.pi)/ε₀*ε₀
          field_simp
        rw [this,mul_comm]
        exact mul_le_mul_of_nonneg_left logLarge positive.le

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.logGraphMetric_eq_pullback
#print axioms TwoAxisHelicoid.logGraph_density_bounds
#print axioms TwoAxisHelicoid.logGraphEnergy_le
#print axioms TwoAxisHelicoid.cm_multivalued_graph_cutoff
