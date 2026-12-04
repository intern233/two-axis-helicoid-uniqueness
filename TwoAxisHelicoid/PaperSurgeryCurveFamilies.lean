import TwoAxisHelicoid.PaperTransverseFamiliesByTrace
import TwoAxisHelicoid.PaperUnmarkedOrdinarySpinReduction
import TwoAxisHelicoid.PaperJoinedExteriorParameters
import Mathlib.Logic.Equiv.Option

/-! Finite geometric families of regular circles, distinguished components,
and their intrinsic total spin and ordinary singular homology classes. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Bundle
open scoped Topology ContDiff Manifold BigOperators
variable {I J Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]

def spinFamilyOne (u : I→RegularSpinCurve Y) (v : RegularSpinCurve Y) : Option I→RegularSpinCurve Y
  | none => v
  | some i => u i

def spinFamilyTwo (u : I→RegularSpinCurve Y) (v w : RegularSpinCurve Y) : Option (Option I)→RegularSpinCurve Y :=
  spinFamilyOne (spinFamilyOne u w) v

theorem spinFamilyOne_params (u : I→RegularSpinCurve Y) (v : RegularSpinCurve Y) :
    SpinFiberParam (spinFamilyMap (spinFamilyOne u v)) (spinSumMap (spinFamilyMap u) v.map) := by
  let e : SpinFamilyDomain (Option I) ≃ SpinFamilyDomain I ⊕ OrientationCircle :=
    { toFun := fun x=> match x with
        | ⟨none,t⟩ => Sum.inr t
        | ⟨some i,t⟩ => Sum.inl ⟨i,t⟩
      invFun := fun x=> match x with
        | Sum.inr t => ⟨none,t⟩
        | Sum.inl ⟨i,t⟩ => ⟨some i,t⟩
      left_inv := by rintro ⟨(i|i),t⟩ <;> rfl
      right_inv := by rintro (⟨i,t⟩|t) <;> rfl }
  refine ⟨e,?_⟩
  rintro ⟨(i|i),t⟩ <;> rfl

theorem spinFamilyTwo_params (u : I→RegularSpinCurve Y) (v w : RegularSpinCurve Y) :
    SpinFiberParam (spinFamilyMap (spinFamilyTwo u v w)) (spinSumMap (spinFamilyMap u) (spinPairCircleMap v.map w.map)) := by
  let e : SpinFamilyDomain (Option (Option I)) ≃ SpinFamilyDomain I ⊕ (OrientationCircle ⊕ OrientationCircle) :=
    { toFun := fun x=> match x with
        | ⟨none,t⟩ => Sum.inr (Sum.inl t)
        | ⟨some none,t⟩ => Sum.inr (Sum.inr t)
        | ⟨some (some i),t⟩ => Sum.inl ⟨i,t⟩
      invFun := fun x=> match x with
        | Sum.inl ⟨i,t⟩ => ⟨some (some i),t⟩
        | Sum.inr (Sum.inl t) => ⟨none,t⟩
        | Sum.inr (Sum.inr t) => ⟨some none,t⟩
      left_inv := by rintro ⟨(i|(_|i)),t⟩ <;> rfl
      right_inv := by rintro (⟨i,t⟩|(t|t)) <;> rfl }
  refine ⟨e,?_⟩
  rintro ⟨(i|(_|i)),t⟩ <;> rfl

theorem SpinFiberParam.symm {X Z Y : Type} {a : X→Y} {b : Z→Y} (h : SpinFiberParam a b) : SpinFiberParam b a := by
  obtain ⟨e,h⟩ := h
  exact ⟨e.symm,fun x=>by simpa only [Equiv.apply_symm_apply] using (h (e.symm x)).symm⟩

theorem SpinFiberParam.trans {X Y Z W : Type} {a : X→W} {b : Y→W} {c : Z→W} (h : SpinFiberParam a b)
    (k : SpinFiberParam b c) : SpinFiberParam a c := by
  obtain ⟨e,h⟩ := h
  obtain ⟨f,k⟩ := k
  exact ⟨e.trans f,fun x=>(h x).trans (k (e x))⟩

theorem spinFamily_reindex_param (u : I→RegularSpinCurve Y) (e : J ≃ I) :
    SpinFiberParam (spinFamilyMap (u ∘ e)) (spinFamilyMap u) := by
  let F : SpinFamilyDomain J ≃ SpinFamilyDomain I :=
    { toFun := fun x=>⟨e x.1,x.2⟩
      invFun := fun x=>⟨e.symm x.1,x.2⟩
      left_inv := by rintro ⟨i,t⟩;simp
      right_inv := by rintro ⟨i,t⟩;simp }
  exact ⟨F,fun _=>rfl⟩


def spinFamilyH1 [Fintype I] (u : I→RegularSpinCurve Y) := ∑ i, geometricCircleHomologyClass (u i).map

structure GoodOrdinarySpinFamily (u : I→RegularSpinCurve Y) : Prop where
  smooth : ∀ i,ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter (u i).map)
  transverse : spinFamilyTransverse u
  finite : (spinCurveMultipleImage (spinFamilyMap u)).Finite
  ordinary : ∀ a b c,spinNoTripleAt (spinFamilyMap u) a b c

theorem spinFamilyH1_one [Fintype I] (u : I→RegularSpinCurve Y) (v : RegularSpinCurve Y) :
    spinFamilyH1 (spinFamilyOne u v) = geometricCircleHomologyClass v.map + spinFamilyH1 u := by
  unfold spinFamilyH1
  rw [Fintype.sum_option]
  rfl

theorem spinFamilyH1_two [Fintype I] (u : I→RegularSpinCurve Y) (v w : RegularSpinCurve Y) :
    spinFamilyH1 (spinFamilyTwo u v w) = geometricCircleHomologyClass v.map +
      (geometricCircleHomologyClass w.map + spinFamilyH1 u) := by
  unfold spinFamilyTwo
  rw [spinFamilyH1_one,spinFamilyH1_one]

variable [IsManifold 𝓘(ℂ) ω Y]
variable (E : Y → Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
    [∀ b,Module ℝ (E b)] [∀ b,IsScalarTower ℝ ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y:=Y)) (hμ : IsSurfaceSpinSquare E μ)

def spinFamilyValue [Fintype I] (u : I→RegularSpinCurve Y) : ZMod 2 := ∑ i,(u i).spinValue E μ hμ

theorem spinFamilyValue_one [Fintype I] (u : I→RegularSpinCurve Y) (v : RegularSpinCurve Y) :
    spinFamilyValue E μ hμ (spinFamilyOne u v) = v.spinValue E μ hμ + spinFamilyValue E μ hμ u := by
  unfold spinFamilyValue
  rw [Fintype.sum_option]
  rfl

theorem spinFamilyValue_two [Fintype I] (u : I→RegularSpinCurve Y) (v w : RegularSpinCurve Y) :
    spinFamilyValue E μ hμ (spinFamilyTwo u v w) = v.spinValue E μ hμ +
      (w.spinValue E μ hμ + spinFamilyValue E μ hμ u) := by
  unfold spinFamilyTwo
  rw [spinFamilyValue_one,spinFamilyValue_one]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinFamilyTwo_params
