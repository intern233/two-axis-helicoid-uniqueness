import TwoAxisHelicoid.PaperSpinSaddleSplitParameters
import TwoAxisHelicoid.PaperSpinMatchedCompactQuotients

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology Complex Metric Manifold Function
open scoped Manifold ContDiff
local notation "Rp" => 𝓘(ℝ,ℂ)

theorem spinSaddle_normalized_seam {s a d:ℝ} (I:Type) (sw:Bool) (ss:s*s=1) (u:spinSaddleClosedCore s a d) (x:SpinSaddleStrips d) :
    SpinSaddleSeam (I:=I) u (Sum.inr x.1,x.2) sw ↔ SpinSaddleSeam (spinSaddleNormalizeCore sw ss u) (spinSaddleTargetStrip sw ss x) true := by
  let k:=spinSaddleTimeSign sw s
  have kk:k*k=1:=spinSaddleTimeSign_sq ss sw
  have nz:k≠0:=by intro eq;rw [eq,zero_mul] at kk;exact zero_ne_one kk
  have ip:Injective (spinSaddleCoordinateOrder sw):=(spinSaddleCoordinateOrder_involutive sw).injective
  change (u.1.2=x.2.1 ∧ ∃ n last:Bool,(Sum.inr x.1:SpinMorseExteriorParameters I)=Sum.inr (n,spinSaddleCutEndpoint last) ∧ _) ↔
    (k*u.1.2=k*x.2.1 ∧ ∃ n last:Bool,(Sum.inr x.1:SpinMorseExteriorParameters Empty)=Sum.inr (n,spinSaddleCutEndpoint last) ∧ spinSaddleCoordinateOrder sw u.1.1=_)
  simp only [Sum.inr.injEq,mul_right_inj' nz]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨n,last,eq,pin⟩
    exact ⟨n,last,eq,(congrArg (spinSaddleCoordinateOrder sw) pin).trans (spinSaddleCoordinateOrder_pin sw n last _)⟩
  · rintro ⟨n,last,eq,pin⟩
    exact ⟨n,last,eq,ip (pin.trans (spinSaddleCoordinateOrder_pin sw n last _).symm)⟩

theorem spinSaddleTargetStrip_injective {s d:ℝ} (sw:Bool) (ss:s*s=1) : Injective (spinSaddleTargetStrip sw ss (d:=d)) := by
  intro x y eq
  exact Prod.ext (Sum.inr.inj (congrArg Prod.fst eq)) ((spinSaddleIntervalFlip (spinSaddleTimeSign_sq ss sw) d).injective (congrArg Prod.snd eq))

variable {Y Z:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [TopologicalSpace Z] [ChartedSpace ℂ Z]
  {f w:Y→ℝ} {g v:Z→ℝ} {h j s a d:ℝ} {cy:PartialDiffeomorph Rp Rp Y ℂ ∞} {cz:PartialDiffeomorph Rp Rp Z ℂ ∞}
  {I:Type} {sw:Bool} (K:SpinSaddleCutData f w h s a cy) (D:SpinSaddleExteriorCoordinates f h a cy sw I)
  (L:SpinSaddleCutData g v j 1 a cz) (E:SpinSaddleExteriorCoordinates g j a cz true Empty)

theorem spinSaddleSplit_mixed (ss:s*s=1) (u:spinSaddleClosedCore s a d) (p:SpinMorseExteriorParameters I × Icc (-d) d) :
    K.insertCore u=K.insertOutside D p ↔ spinSaddleSplitMap L E I sw ss d (Sum.inl u)=spinSaddleSplitMap L E I sw ss d (Sum.inr p) := by
  have sn:s≠0:=by intro eq;rw [eq,zero_mul] at ss;exact zero_ne_one ss
  rw [K.insert_seam D sn]
  rcases p with ⟨p,t⟩
  rcases p with q|x
  · constructor
    · rintro ⟨_,n,last,impossible,_⟩;cases impossible
    · intro impossible;cases impossible
  · change _ ↔ Sum.inr (α:=SpinSaddleCylinders I d) (L.insertCore (spinSaddleNormalizeCore sw ss u))=Sum.inr (L.insertOutside E (spinSaddleTargetStrip sw ss (x,t)))
    rw [Sum.inr.injEq,L.insert_seam E one_ne_zero]
    exact spinSaddle_normalized_seam I sw ss u (x,t)

theorem spinSaddleSplit_outer_inj (ss:s*s=1) : Injective (fun x:SpinMorseExteriorParameters I × Icc (-d) d=>spinSaddleSplitMap L E I sw ss d (Sum.inr x)) := by
  rintro ⟨(q|x),t⟩ ⟨(p|y),v'⟩ eq
  · change Sum.inl (q,t)=Sum.inl (p,v') at eq
    exact congrArg (fun z:SpinSaddleCylinders I d=>(Sum.inl z.1,z.2)) (Sum.inl.inj eq)
  · cases eq
  · cases eq
  · have hp:=L.insertOutside_injective E (Sum.inr.inj eq)
    have pair:=spinSaddleTargetStrip_injective sw ss hp
    exact congrArg (fun w:SpinSaddleStrips d=>(Sum.inr w.1,w.2)) pair

theorem spinSaddleSplit_kernel (ss:s*s=1) (x y:SpinSaddlePieceParameters s a d I) :
    K.insert D d x=K.insert D d y ↔ spinSaddleSplitMap L E I sw ss d x=spinSaddleSplitMap L E I sw ss d y := by
  rcases x with x|x <;> rcases y with y|y
  · change K.insertCore x=K.insertCore y ↔ Sum.inr (α:=SpinSaddleCylinders I d) (L.insertCore (spinSaddleNormalizeCore sw ss x))=Sum.inr (L.insertCore (spinSaddleNormalizeCore sw ss y))
    rw [Sum.inr.injEq,L.insertCore_injective.eq_iff,(spinSaddleNormalizeCore sw ss).injective.eq_iff,K.insertCore_injective.eq_iff]
  · exact spinSaddleSplit_mixed K D L E ss x y
  · exact eq_comm.trans ((spinSaddleSplit_mixed K D L E ss y x).trans eq_comm)
  · change K.insertOutside D x=K.insertOutside D y ↔ _
    exact (K.insertOutside_injective D).eq_iff.trans (spinSaddleSplit_outer_inj L E ss).eq_iff.symm

def spinSaddleSplitHomeomorph [T2Space Y] [T2Space Z] [Finite I] (ss:s*s=1) (d:ℝ) :
    spinLocalizedMorseBand f w h d ≃ₜ SpinSaddleCylinders I d ⊕ spinLocalizedMorseBand g v j d :=
  spinMatchedQuotientHomeomorph (K.insert_quotient D d) (spinSaddleSplitMap_quotient L E I sw ss d) (spinSaddleSplit_kernel K D L E ss)

theorem spinSaddleSplitHomeomorph_on_pieces [T2Space Y] [T2Space Z] [Finite I] (ss:s*s=1) (d:ℝ) (p:SpinSaddlePieceParameters s a d I) :
    spinSaddleSplitHomeomorph K D L E ss d (K.insert D d p)=spinSaddleSplitMap L E I sw ss d p :=
  spinMatchedQuotientHomeomorph_apply _ _ _ _
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinSaddleSplitHomeomorph
