import TwoAxisHelicoid.PaperSpinSaddleCylinderSmoothPatches
import TwoAxisHelicoid.PaperSpinMorseMotionRestriction

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology Metric Filter Function Manifold
open scoped Manifold ContDiff
local notation "Rp" => 𝓘(ℝ,ℂ)
local notation "RR" => ModelWithCorners.prod 𝓘(ℝ) 𝓘(ℝ)

variable {Y Z:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [TopologicalSpace Z] [ChartedSpace ℂ Z]
  {f w:Y→ℝ} {g v:Z→ℝ} {h j d:ℝ} {I:Type}

def SpinPhysicalRightPatch (A:Set Y) (C:Set Z) (d:ℝ) (I:Type) (H:A ≃ₜ SpinSaddleCylinders I d ⊕ C) (x:A) : Prop :=
  ∃ (z:C) (F:Y→Z) (G:Z→Y), H x=Sum.inr z ∧ ContMDiffAt Rp Rp ∞ F x.1 ∧ ContMDiffAt Rp Rp ∞ G z.1 ∧
    ∀ᶠ y in 𝓝 x,∃u:C,H y=Sum.inr u ∧ F y.1=u.1 ∧ G u.1=y.1

def SpinPhysicalCirclePatch (A:Set Y) (C:Set Z) (d:ℝ) (I:Type) (H:A ≃ₜ SpinSaddleCylinders I d ⊕ C) (x:A) : Prop :=
  ∃ (i:I) (θ:ℝ) (t:Icc (-d) d) (F:Y→ℝ×ℝ) (G:ℝ×ℝ→Y),H x=Sum.inl (⟨i,(θ:OrientationCircle)⟩,t) ∧ F x.1=(θ,t.1) ∧
    ContMDiffAt Rp RR ∞ F x.1 ∧ ContMDiffAt RR Rp ∞ G (θ,t.1) ∧
    ∀ᶠ y in 𝓝 x,∃ (r:ℝ) (e:Icc (-d) d),H y=Sum.inl (⟨i,(r:OrientationCircle)⟩,e) ∧ F y.1=(r,e.1) ∧ G (r,e.1)=y.1

def spinSaddleUnlocalize (H:spinLocalizedMorseBand f w h d ≃ₜ SpinSaddleCylinders I d ⊕ spinLocalizedMorseBand g v j d)
    (A:spinLocalizedMorseBand f w h d ≃ₜ spinPhysicalMorseBand f h d) (C:spinLocalizedMorseBand g v j d ≃ₜ spinPhysicalMorseBand g j d) :
    spinPhysicalMorseBand f h d ≃ₜ SpinSaddleCylinders I d ⊕ spinPhysicalMorseBand g j d :=
  (A.symm.trans H).trans ((Homeomorph.refl _).sumCongr C)

omit [ChartedSpace ℂ Y] [ChartedSpace ℂ Z] in
theorem spinUnlocalize_right_apply (H:spinLocalizedMorseBand f w h d ≃ₜ SpinSaddleCylinders I d ⊕ spinLocalizedMorseBand g v j d)
    (A:spinLocalizedMorseBand f w h d ≃ₜ spinPhysicalMorseBand f h d) (C:spinLocalizedMorseBand g v j d ≃ₜ spinPhysicalMorseBand g j d)
    (x:spinPhysicalMorseBand f h d) {z:spinLocalizedMorseBand g v j d} (eq:H (A.symm x)=Sum.inr z) :
    spinSaddleUnlocalize H A C x=Sum.inr (C z) := congrArg ((Homeomorph.refl _).sumCongr C) eq

omit [ChartedSpace ℂ Y] [ChartedSpace ℂ Z] in
theorem spinUnlocalize_left_apply (H:spinLocalizedMorseBand f w h d ≃ₜ SpinSaddleCylinders I d ⊕ spinLocalizedMorseBand g v j d)
    (A:spinLocalizedMorseBand f w h d ≃ₜ spinPhysicalMorseBand f h d) (C:spinLocalizedMorseBand g v j d ≃ₜ spinPhysicalMorseBand g j d)
    (x:spinPhysicalMorseBand f h d) {z:SpinSaddleCylinders I d} (eq:H (A.symm x)=Sum.inl z) :
    spinSaddleUnlocalize H A C x=Sum.inl z := congrArg ((Homeomorph.refl _).sumCongr C) eq
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinUnlocalize_right_apply
