import TwoAxisHelicoid.PaperSpinPhysicalSaddlePatchTypes

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology Metric Filter Function Manifold
open scoped Manifold ContDiff
local notation "Rp" => 𝓘(ℝ,ℂ)

variable {Y Z:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [TopologicalSpace Z] [ChartedSpace ℂ Z]
  {f w:Y→ℝ} {g v:Z→ℝ} {h j s a d:ℝ} {cy:PartialDiffeomorph Rp Rp Y ℂ ∞} {cz:PartialDiffeomorph Rp Rp Z ℂ ∞}
  {I:Type} {sw:Bool} (K:SpinSaddleCutData f w h s a cy) (D:SpinSaddleExteriorCoordinates f h a cy sw I)
  (L:SpinSaddleCutData g v j 1 a cz) (E:SpinSaddleExteriorCoordinates g j a cz true Empty)
variable [T2Space Y] [T2Space Z] [Finite I]

def spinSaddleLocalizedHeight (k:ℝ) : SpinSaddleCylinders I d ⊕ spinLocalizedMorseBand g v j d → ℝ :=
  Sum.elim (fun c=>c.2.1) (fun z=>k*z.1.2)

theorem spinSaddleSplit_height (ss:s*s=1) (x:spinLocalizedMorseBand f w h d) :
    spinSaddleLocalizedHeight (spinSaddleTimeSign sw s) (spinSaddleSplitHomeomorph K D L E ss d x)=x.1.2 := by
  let k:=spinSaddleTimeSign sw s
  have sign (u:ℝ):k*(k*u)=u:=by rw [←mul_assoc,spinSaddleTimeSign_sq ss sw,one_mul]
  obtain ⟨p,rfl⟩:=K.insert_surjective D d x
  rw [spinSaddleSplitHomeomorph_on_pieces]
  rcases p with p|⟨(p|p),t⟩
  · exact sign p.1.2
  · rfl
  · exact sign t.1

def spinSaddlePhysicalHeight (g:Z→ℝ) (j k:ℝ) : SpinSaddleCylinders I d ⊕ spinPhysicalMorseBand g j d → ℝ :=
  Sum.elim (fun c=>c.2.1) (fun z=>k*(g z.1-j))

theorem spinSaddleUnlocalize_height (ss:s*s=1) (B:SpinCriticalBandMotion f w h) (Q:SpinCriticalBandMotion g v j)
    (sf:ContMDiff Rp 𝓘(ℝ) ∞ f) (sg:ContMDiff Rp 𝓘(ℝ) ∞ g) (dp:0<d) (bs:d≤B.radius) (qs:d≤Q.radius) (x:spinPhysicalMorseBand f h d) :
    let A:=B.restrictedHomeomorph sf dp bs
    let C:=Q.restrictedHomeomorph sg dp qs
    let H:=spinSaddleSplitHomeomorph K D L E ss d
    spinSaddlePhysicalHeight g j (spinSaddleTimeSign sw s) (spinSaddleUnlocalize H A C x)=f x.1-h := by
  let A:=B.restrictedHomeomorph sf dp bs
  let C:=Q.restrictedHomeomorph sg dp qs
  let H:=spinSaddleSplitHomeomorph K D L E ss d
  let k:=spinSaddleTimeSign sw s
  let y:=A.symm x
  change spinSaddlePhysicalHeight g j k (spinSaddleUnlocalize H A C x)=f x.1-h
  have time:y.1.2=f x.1-h:=((B.restrict dp bs).target x.1 x.2).2.1
  have info:spinSaddleLocalizedHeight k (H y)=y.1.2:=spinSaddleSplit_height K D L E ss y
  cases eq:H y with
  | inl q =>
    rw [spinUnlocalize_left_apply _ _ _ _ eq]
    exact ((congrArg (spinSaddleLocalizedHeight k) eq).symm.trans info).trans time
  | inr z =>
    rw [spinUnlocalize_right_apply _ _ _ _ eq]
    have ht:g (C z).1=j+z.1.2:=((Q.restrict dp qs).source z.1 z.2).2.2
    change k*(g (C z).1-j)=f x.1-h
    rw [ht,add_sub_cancel_left]
    exact ((congrArg (spinSaddleLocalizedHeight k) eq).symm.trans info).trans time
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinSaddleUnlocalize_height
