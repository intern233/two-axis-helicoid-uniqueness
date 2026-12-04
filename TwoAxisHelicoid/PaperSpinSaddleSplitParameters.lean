import TwoAxisHelicoid.PaperSpinSaddleNormalizedPieces
import TwoAxisHelicoid.PaperSpinSaddleCutKernel

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology Complex Filter Metric Manifold Function
open scoped Manifold ContDiff
local notation "Rp" => 𝓘(ℝ,ℂ)

abbrev SpinSaddleCylinders (I:Type) (d:ℝ) := (Σ _:I,OrientationCircle) × Icc (-d) d
abbrev SpinSaddleStrips (d:ℝ) := (Bool × Icc (0:ℝ) 1) × Icc (-d) d

variable {Z:Type} [TopologicalSpace Z] [ChartedSpace ℂ Z] {g v:Z→ℝ} {j s a d:ℝ}
  {c:PartialDiffeomorph Rp Rp Z ℂ ∞} (L:SpinSaddleCutData g v j 1 a c)
  (E:SpinSaddleExteriorCoordinates g j a c true Empty)

def spinSaddleTargetStrip (sw:Bool) (ss:s*s=1) (x:SpinSaddleStrips d) :
    SpinMorseExteriorParameters Empty × Icc (-d) d :=
  (Sum.inr x.1,spinSaddleIntervalFlip (spinSaddleTimeSign_sq ss sw) d x.2)

def spinSaddleSplitMap (I:Type) (sw:Bool) (ss:s*s=1) (d:ℝ) :
    SpinSaddlePieceParameters s a d I → (SpinSaddleCylinders I d) ⊕ spinLocalizedMorseBand g v j d :=
  Sum.elim (fun u=>Sum.inr (L.insertCore (spinSaddleNormalizeCore sw ss u)))
    (Sum.elim Sum.inl (fun x=>Sum.inr (L.insertOutside E (spinSaddleTargetStrip sw ss x))) ∘ Homeomorph.sumProdDistrib)

theorem spinSaddleTargetStrip_continuous (sw:Bool) (ss:s*s=1) (d:ℝ) :
    Continuous (spinSaddleTargetStrip sw ss (d:=d)) :=
  (continuous_inr.comp continuous_fst).prodMk ((spinSaddleIntervalFlip (spinSaddleTimeSign_sq ss sw) d).continuous.comp continuous_snd)

theorem spinSaddleSplitMap_continuous (I:Type) (sw:Bool) (ss:s*s=1) (d:ℝ) :
    Continuous (spinSaddleSplitMap L E I sw ss d) := by
  have C:=L.insert_continuous E d
  have cin:Continuous (L.insertCore (d:=d)):=C.comp continuous_inl
  have cout:Continuous (L.insertOutside E (d:=d)):=C.comp continuous_inr
  exact (continuous_inr.comp (cin.comp (spinSaddleNormalizeCore sw ss).continuous)).sumElim
    ((continuous_inl.sumElim (continuous_inr.comp (cout.comp (spinSaddleTargetStrip_continuous sw ss d)))).comp Homeomorph.sumProdDistrib.continuous)

theorem spinSaddleSplitMap_surjective (I:Type) (sw:Bool) (ss:s*s=1) (d:ℝ) :
    Surjective (spinSaddleSplitMap L E I sw ss d) := by
  rintro (⟨p,t⟩|y)
  · exact ⟨Sum.inr (Sum.inl p,t),rfl⟩
  · obtain ⟨u,hu⟩:=L.insert_surjective E d y
    rcases u with u|⟨x,t⟩
    · refine ⟨Sum.inl ((spinSaddleNormalizeCore sw ss).symm u),?_⟩
      change Sum.inr (L.insertCore ((spinSaddleNormalizeCore sw ss) ((spinSaddleNormalizeCore sw ss).symm u)))=_
      rw [Homeomorph.apply_symm_apply]
      exact congrArg Sum.inr hu
    · rcases x with ⟨i,z⟩|p
      · exact nomatch i
      · let T:=spinSaddleIntervalFlip (spinSaddleTimeSign_sq ss sw) d
        refine ⟨Sum.inr (Sum.inr p,T.symm t),?_⟩
        change Sum.inr (L.insertOutside E (Sum.inr p,T (T.symm t)))=_
        rw [T.apply_symm_apply]
        exact congrArg Sum.inr hu

theorem spinSaddleSplitMap_quotient [T2Space Z] (I:Type) [Finite I] (sw:Bool) (ss:s*s=1) (d:ℝ) :
    IsQuotientMap (spinSaddleSplitMap L E I sw ss d) :=
  (spinSaddleSplitMap_continuous L E I sw ss d).isClosedMap.isQuotientMap
    (spinSaddleSplitMap_continuous L E I sw ss d) (spinSaddleSplitMap_surjective L E I sw ss d)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinSaddleSplitMap_quotient
