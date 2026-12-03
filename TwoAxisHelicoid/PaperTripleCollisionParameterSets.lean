import TwoAxisHelicoid.PaperPlanarRelativeTransversality
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Group.Measure

/-! Two independent complex parameters distinguish a triple of charges by a Vandermonde
system. The bad parameters for triples, and for meeting any prescribed countable set
at a charged point, have four-dimensional Lebesgue measure zero. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Metric MeasureTheory
open scoped Topology ContDiff
set_option maxHeartbeats 1700000

private abbrev PlaneParameterPair := ℂ × ℂ

theorem planePair_image_null_of_invariant_direction (F : PlaneParameterPair → PlaneParameterPair)
    (S : Set PlaneParameterPair) (v : PlaneParameterPair) (nv : v≠0)
    (diff : ∀ x∈S,DifferentiableAt ℝ F x) (stable : ∀ x∈S,∀ t : ℝ,F (x+t • v)=F x) :
    volume (F '' S)=0 := by
  have _ : (volume : Measure PlaneParameterPair).IsAddLeftInvariant := Measure.prod.instIsAddLeftInvariant
  have _ : (volume : Measure PlaneParameterPair).IsAddHaarMeasure := ⟨⟩
  apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume (f':=fun x=>fderiv ℝ F x)
    (fun x hx=>(diff x hx).hasFDerivAt.hasFDerivWithinAt)
  intro x hx
  let j := fun t : ℝ=>x+t • v
  have j0 : j 0=x := by simp [j]
  have dj : HasDerivAt j v 0 := by
    have h0 : HasDerivAt (fun t : ℝ => t • v) ((1:ℝ) • v) 0 := (hasDerivAt_id (0:ℝ)).smul_const v
    simpa only [one_smul] using h0.const_add x
  have dF : HasFDerivAt F (fderiv ℝ F x) (j 0) := by simpa only [j0] using (diff x hx).hasFDerivAt
  have d := dF.comp_hasDerivAt 0 dj
  have e : F ∘ j=(fun _ : ℝ=>F x) := funext (stable x hx)
  rw [e] at d
  have zero := d.unique (hasDerivAt_const (0:ℝ) (F x))
  exact LinearMap.det_eq_zero_iff_ker_ne_bot.mpr (fun eq=>nv (show v∈(⊥:Submodule ℝ PlaneParameterPair) from eq ▸ (show v∈LinearMap.ker ((fderiv ℝ F x):PlaneParameterPair →ₗ[ℝ] PlaneParameterPair) from zero)))

def doubleChargedPlaneCurve (f ψ : ℝ→ℂ) (p : ℂ × ℂ) (t : ℝ) := f t+ψ t*p.1+ψ t^2*p.2

def pairedChargeDifference (f ψ : ℝ→ℂ) (a b : ℝ) := (f b-f a)/(ψ a-ψ b)

def tripleCollisionCoefficient (f ψ : ℝ→ℂ) (a b c : ℝ) :=
  (pairedChargeDifference f ψ a b-pairedChargeDifference f ψ a c)/(ψ b-ψ c)

def tripleCollisionParameter (f ψ : ℝ→ℂ) (x : ℂ × ℂ) : ℂ × ℂ :=
  let a:=x.1.re;let b:=x.1.im;let c:=x.2.re
  let w:=tripleCollisionCoefficient f ψ a b c
  (pairedChargeDifference f ψ a b-(ψ a+ψ b)*w,w)

theorem tripleCollisionParameter_unique (f ψ : ℝ→ℂ) (p : ℂ × ℂ) {a b c : ℝ}
    (ab : ψ a≠ψ b) (ac : ψ a≠ψ c) (bc : ψ b≠ψ c)
    (eqab : doubleChargedPlaneCurve f ψ p a=doubleChargedPlaneCurve f ψ p b)
    (eqac : doubleChargedPlaneCurve f ψ p a=doubleChargedPlaneCurve f ψ p c) :
    tripleCollisionParameter f ψ (⟨a,b⟩,(c:ℂ))=p := by
  have slope {j k : ℝ} (nz : ψ j≠ψ k) (e : doubleChargedPlaneCurve f ψ p j=doubleChargedPlaneCurve f ψ p k) :
      pairedChargeDifference f ψ j k=p.1+(ψ j+ψ k)*p.2 := by
    apply (div_eq_iff (sub_ne_zero.mpr nz)).mpr
    unfold doubleChargedPlaneCurve at e
    linear_combination -e
  have e₁ := slope ab eqab
  have e₂ := slope ac eqac
  have w : tripleCollisionCoefficient f ψ a b c=p.2 := by
    unfold tripleCollisionCoefficient
    apply (div_eq_iff (sub_ne_zero.mpr bc)).mpr
    linear_combination e₁-e₂
  apply Prod.ext
  · change pairedChargeDifference f ψ a b-(ψ a+ψ b)*tripleCollisionCoefficient f ψ a b c=p.1
    rw [w,e₁]
    ring
  · exact w

theorem tripleCollisionParameter_null (f ψ : ℝ→ℂ) (U : Set ℝ) (df : ∀ t∈U,DifferentiableAt ℝ f t)
    (dψ : ∀ t∈U,DifferentiableAt ℝ ψ t) :
    let S : Set (ℂ × ℂ) := {x | x.1.re∈U ∧ x.1.im∈U ∧ x.2.re∈U ∧
      ψ x.1.re≠ψ x.1.im ∧ ψ x.1.re≠ψ x.2.re ∧ ψ x.1.im≠ψ x.2.re}
    volume (tripleCollisionParameter f ψ '' S)=0 := by
  intro S
  apply planePair_image_null_of_invariant_direction _ _ ((0:ℂ),I)
    (fun h=>Complex.I_ne_zero (congrArg Prod.snd h))
  · intro x hx
    obtain ⟨a,b,c,ab,ac,bc⟩ := hx
    let A := fun x : ℂ × ℂ=>x.1.re
    let B := fun x : ℂ × ℂ=>x.1.im
    let C := fun x : ℂ × ℂ=>x.2.re
    have da : DifferentiableAt ℝ A x := Complex.reCLM.differentiableAt.comp x differentiableAt_fst
    have db : DifferentiableAt ℝ B x := Complex.imCLM.differentiableAt.comp x differentiableAt_fst
    have dc : DifferentiableAt ℝ C x := Complex.reCLM.differentiableAt.comp x differentiableAt_snd
    have s₁ : DifferentiableAt ℝ (fun y=>pairedChargeDifference f ψ (A y) (B y)) x :=
      realDifferentiableAt_complex_quotient (((df _ b).comp x db).sub ((df _ a).comp x da)) (((dψ _ a).comp x da).sub ((dψ _ b).comp x db)) (sub_ne_zero.mpr ab)
    have s₂ : DifferentiableAt ℝ (fun y=>pairedChargeDifference f ψ (A y) (C y)) x :=
      realDifferentiableAt_complex_quotient (((df _ c).comp x dc).sub ((df _ a).comp x da)) (((dψ _ a).comp x da).sub ((dψ _ c).comp x dc)) (sub_ne_zero.mpr ac)
    have dw : DifferentiableAt ℝ (fun y=>tripleCollisionCoefficient f ψ (A y) (B y) (C y)) x :=
      realDifferentiableAt_complex_quotient (s₁.sub s₂) (((dψ _ b).comp x db).sub ((dψ _ c).comp x dc)) (sub_ne_zero.mpr bc)
    exact (s₁.sub ((((dψ _ a).comp x da).add ((dψ _ b).comp x db)).mul dw)).prodMk dw
  · intro x _ t
    simp [tripleCollisionParameter,Complex.real_smul,Complex.mul_re]

def chargedPointCollisionParameter (f ψ : ℝ→ℂ) (q : ℂ) (x : ℂ × ℂ) : ℂ × ℂ :=
  (((q-f x.1.re)/ψ x.1.re)-ψ x.1.re*x.2,x.2)

theorem chargedPointCollisionParameter_unique (f ψ : ℝ→ℂ) (q : ℂ) (p : ℂ × ℂ) {a : ℝ} (nz : ψ a≠0)
    (eq : doubleChargedPlaneCurve f ψ p a=q) :
    chargedPointCollisionParameter f ψ q ((a:ℂ),p.2)=p := by
  apply Prod.ext
  · change (q-f a)/ψ a-ψ a*p.2=p.1
    rw [←eq]
    unfold doubleChargedPlaneCurve
    field_simp [nz]
    ring
  · rfl

theorem chargedPointCollisionParameter_null (f ψ : ℝ→ℂ) (U : Set ℝ) (df : ∀ t∈U,DifferentiableAt ℝ f t)
    (dψ : ∀ t∈U,DifferentiableAt ℝ ψ t) (q : ℂ) :
    volume (chargedPointCollisionParameter f ψ q '' {x : ℂ × ℂ | x.1.re∈U ∧ ψ x.1.re≠0})=0 := by
  apply planePair_image_null_of_invariant_direction _ _ (I,(0:ℂ))
    (fun h=>Complex.I_ne_zero (congrArg Prod.fst h))
  · intro x hx
    have dr : DifferentiableAt ℝ (fun y : ℂ × ℂ=>y.1.re) x := Complex.reCLM.differentiableAt.comp x differentiableAt_fst
    have fq := (df _ hx.1).comp x dr
    have sq := (dψ _ hx.1).comp x dr
    exact ((realDifferentiableAt_complex_quotient ((differentiableAt_const q).sub fq) sq hx.2).sub (sq.mul differentiableAt_snd)).prodMk differentiableAt_snd
  · intro x _ t
    simp [chargedPointCollisionParameter,Complex.real_smul,Complex.mul_re]

end TwoAxisHelicoid.Paper
