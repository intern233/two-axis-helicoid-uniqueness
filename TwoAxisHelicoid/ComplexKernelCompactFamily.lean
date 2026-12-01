import TwoAxisHelicoid.ComplexThetaCompactFamily
import TwoAxisHelicoid.ComplexHorizontalFunction
import Mathlib.Topology.ContinuousMap.Units

/-! # Actual analytic kernel families in the supremum-norm function algebra -/
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter
open scoped Topology
variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

omit [CompactSpace K] in
/-- Inversion in the continuous-function Banach algebra is pointwise reciprocal
at every actual unit. -/
theorem continuousMap_ringInverse_apply {f : C(K,ℂ)} (h : IsUnit f) (x : K) :
    Ring.inverse f x=(f x)⁻¹ := by
  have hn := (ContinuousMap.isUnit_iff_forall_ne_zero f).mp h x
  apply mul_right_cancel₀ hn
  rw [inv_mul_cancel₀ hn]
  exact congrArg (fun g : C(K,ℂ) => g x) (Ring.inverse_mul_cancel f h)

theorem analyticAt_continuousMap_inverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → C(K,ℂ)} {p : E} (hf : AnalyticAt ℂ f p) (hu : IsUnit (f p)) :
    AnalyticAt ℂ (fun q => Ring.inverse (f q)) p := by
  have hi := analyticAt_inverse (𝕜:=ℂ) hu.unit
  rw [hu.unit_spec] at hi
  exact hi.comp hf

private theorem continuousMap_exp_apply (f : C(K,ℂ)) (x : K) :
    NormedSpace.exp f x=Complex.exp (f x) := by
  simpa only [Complex.exp_eq_exp_ℂ,ContinuousMap.evalAlgHom_apply] using!
    NormedSpace.map_exp (ContinuousMap.evalAlgHom (S:=ℂ) (R:=ℂ) x) (ContinuousMap.evalCLM ℂ x).continuous f

/-- A scaled theta family, with a fixed continuous displacement. -/
def compactTheta (v : C(K,ℂ)) (j : ℕ) (t z : ℂ) : C(K,ℂ) :=
  complexThetaShiftMap ((Real.pi/2:ℂ) • v) j (t,Real.pi*z/2)

theorem compactTheta_apply (v : C(K,ℂ)) (j : ℕ) {t : ℂ} (ht : 0<t.re) (z : ℂ) (x : K) :
    compactTheta v j t z x=complexThetaJet t j (Real.pi*(z+v x)/2) := by
  rw [compactTheta,complexThetaShiftMap_apply _ ht]
  congr 1
  change Real.pi*z/2+(Real.pi/2:ℂ)*v x=Real.pi*(z+v x)/2
  ring

theorem compactTheta_analyticAt_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : C(K,ℂ)) (j : ℕ) {t z : E → ℂ} {p : E}
    (ht : AnalyticAt ℂ t p) (hz : AnalyticAt ℂ z p) (hpos : 0<(t p).re) :
    AnalyticAt ℂ (fun q => compactTheta v j (t q) (z q)) p := by
  exact (complexThetaShiftMap_analyticAt ((Real.pi/2:ℂ) • v) hpos j).comp
    (ht.prod ((analyticAt_const.mul hz).div_const))

/-- Entirely actual algebra-valued expression: quotients are implemented by
Banach-algebra inverse, and evaluated only after their unit property is proved. -/
def complexKernelCompactFamily (v : C(K,ℂ)) (p : ℂ × ℂ × ℂ) : C(K,ℂ) :=
  ((Real.pi:ℂ) • compactTheta 0 1 p.1 0 * Ring.inverse ((2:ℂ) • compactTheta 0 0 p.1 p.2.1))^2 *
  (compactTheta v 0 p.1 (p.2.2-p.2.1) * Ring.inverse (compactTheta v 0 p.1 p.2.2))^2 *
  NormedSpace.exp (((p.2.1-1)*Real.pi) •
    (compactTheta v 1 p.1 p.2.2 * Ring.inverse (compactTheta v 0 p.1 p.2.2)))

theorem complexKernelCompactFamily_analyticAt (v : C(K,ℂ)) {t a z : ℂ}
    (ht : 0<t.re) (ha : complexThetaJet t 0 (Real.pi*a/2)≠0)
    (hz : ∀ x,complexThetaJet t 0 (Real.pi*(z+v x)/2)≠0) :
    AnalyticAt ℂ (complexKernelCompactFamily v) (t,a,z) := by
  have aT : AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ => p.1) (t,a,z) := analyticAt_fst
  have aA : AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ => p.2.1) (t,a,z) := analyticAt_fst.comp analyticAt_snd
  have aZ : AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ => p.2.2) (t,a,z) := analyticAt_snd.comp analyticAt_snd
  have hn := compactTheta_analyticAt_comp (0:C(K,ℂ)) 1 aT (analyticAt_const (v:=(0:ℂ))) ht
  have hA := (analyticAt_const (v:=(2:ℂ))).smul (compactTheta_analyticAt_comp (0:C(K,ℂ)) 0 aT aA ht)
  have hZ := compactTheta_analyticAt_comp v 0 aT aZ ht
  have hZ1 := compactTheta_analyticAt_comp v 1 aT aZ ht
  have hM := compactTheta_analyticAt_comp v 0 aT (aZ.sub aA) ht
  have uA : IsUnit ((2:ℂ) • compactTheta (0:C(K,ℂ)) 0 t a) := by
    apply (ContinuousMap.isUnit_iff_forall_ne_zero _).mpr
    intro x
    simpa only [ContinuousMap.smul_apply,compactTheta_apply _ _ ht,ContinuousMap.zero_apply,
      add_zero,smul_eq_mul] using mul_ne_zero (by norm_num : (2:ℂ)≠0) ha
  have uZ : IsUnit (compactTheta v 0 t z) := by
    apply (ContinuousMap.isUnit_iff_forall_ne_zero _).mpr
    intro x
    rw [compactTheta_apply _ _ ht]
    exact hz x
  have iA := analyticAt_continuousMap_inverse hA uA
  have iZ := analyticAt_continuousMap_inverse hZ uZ
  have he := (((aA.sub (analyticAt_const (v:=(1:ℂ)))).mul (analyticAt_const (v:=(Real.pi:ℂ)))).smul (hZ1.mul iZ))
  have hexp := (NormedSpace.exp_analytic (𝕂:=ℂ) _).comp he
  simpa only [complexKernelCompactFamily,Pi.smul_apply,Pi.mul_apply,Pi.pow_apply,Pi.sub_apply] using!
    (((analyticAt_const (v:=(Real.pi:ℂ))).smul hn).mul iA).pow 2 |>.mul ((hM.mul iZ).pow 2) |>.mul hexp

/-- Evaluation is exactly the original kernel, not a new analytic surrogate. -/
theorem complexKernelCompactFamily_apply (v : C(K,ℂ)) {t a z : ℂ}
    (ht : 0<t.re) (ha : complexThetaJet t 0 (Real.pi*a/2)≠0)
    (hz : ∀ x,complexThetaJet t 0 (Real.pi*(z+v x)/2)≠0) (x : K) :
    complexKernelCompactFamily v (t,a,z) x=complexA t a (z+v x) := by
  have uA : IsUnit ((2:ℂ) • compactTheta (0:C(K,ℂ)) 0 t a) := by
    apply (ContinuousMap.isUnit_iff_forall_ne_zero _).mpr
    intro y
    simpa only [ContinuousMap.smul_apply,compactTheta_apply _ _ ht,ContinuousMap.zero_apply,
      add_zero,smul_eq_mul] using mul_ne_zero (by norm_num : (2:ℂ)≠0) ha
  have uZ : IsUnit (compactTheta v 0 t z) := by
    apply (ContinuousMap.isUnit_iff_forall_ne_zero _).mpr
    intro y
    rw [compactTheta_apply _ _ ht]
    exact hz y
  unfold complexKernelCompactFamily
  simp only [ContinuousMap.mul_apply,ContinuousMap.pow_apply,ContinuousMap.smul_apply,
    continuousMap_ringInverse_apply uA,continuousMap_ringInverse_apply uZ,continuousMap_exp_apply,
    compactTheta_apply _ _ ht,ContinuousMap.zero_apply,add_zero,smul_eq_mul]
  unfold complexA complexThetaQuotient
  rw [show z-a+v x=z+v x-a by ring]
  simp only [mul_zero,div_eq_mul_inv,zero_mul]

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.complexKernelCompactFamily_analyticAt
#print axioms TwoAxisHelicoid.complexKernelCompactFamily_apply
