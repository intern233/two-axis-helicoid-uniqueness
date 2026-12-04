import TwoAxisHelicoid.PaperSurgeryCurveFamilies

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Bundle
open scoped Topology ContDiff Manifold BigOperators
variable {I J X Z Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y]

theorem GoodOrdinarySpinFamily.transport [Finite J] {u : I→RegularSpinCurve Y} {v : J→RegularSpinCurve Y}
    (good : GoodOrdinarySpinFamily u) (smooth : ∀ j,ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter (v j).map))
    (param : SpinFiberParam (spinFamilyMap v) (spinFamilyMap u)) : GoodOrdinarySpinFamily v := by
  have no := param.noTriple good.ordinary
  refine ⟨smooth,spinFamilyTransverse_of_ordinary_trace u v good.transverse param.multipleImage.subset no ?_,
    param.multipleImage ▸ good.finite,no⟩
  intro q _
  rw [param.range]
  exact Eventually.of_forall (fun _=>id)

theorem GoodOrdinarySpinFamily.after_surgery [Finite J] {u : I→RegularSpinCurve Y} {v : J→RegularSpinCurve Y}
    (good : GoodOrdinarySpinFamily u) (smooth : ∀ j,ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter (v j).map))
    {A : X→Y} {B : Z→Y} (inMap : SpinFiberParam (spinFamilyMap u) A) (outMap : SpinFiberParam (spinFamilyMap v) B)
    (p : Y) (erase : spinCurveMultipleImage B=spinCurveMultipleImage A \ {p})
    (no : ∀ x y z,spinNoTripleAt B x y z)
    (trace : ∀ q∈spinCurveMultipleImage B,∀ᶠ z in 𝓝 q,z∈range A ↔ z∈range B) :
    GoodOrdinarySpinFamily v := by
  have sets : spinCurveMultipleImage (spinFamilyMap v)=spinCurveMultipleImage (spinFamilyMap u) \ {p} := by
    rw [outMap.multipleImage,inMap.multipleImage,erase]
  have no' := outMap.noTriple no
  refine ⟨smooth,spinFamilyTransverse_of_ordinary_trace u v good.transverse (sets ▸ sdiff_subset) no' ?_,
    sets ▸ good.finite.sdiff,no'⟩
  intro q h
  rw [inMap.range,outMap.range]
  exact (trace q (outMap.multipleImage ▸ h)).mono (fun _ z=>z.mp)

theorem GoodOrdinarySpinFamily.reindex [Finite J] {u : I→RegularSpinCurve Y} (good : GoodOrdinarySpinFamily u)
    (e : J ≃ I) : GoodOrdinarySpinFamily (u ∘ e) :=
  good.transport (fun j=>good.smooth (e j)) (spinFamily_reindex_param u e)

omit [T2Space Y] in
theorem spinFamilyH1_reindex [Fintype I] [Fintype J] (u : I→RegularSpinCurve Y) (e : J ≃ I) :
    spinFamilyH1 (u ∘ e)=spinFamilyH1 u := Fintype.sum_equiv e _ _ (fun _=>rfl)

omit [T2Space Y] in
theorem spinRotateOne_param (u : I→RegularSpinCurve Y) (v : RegularSpinCurve Y)
    (sv : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter v.map)) (r : ℝ) :
    SpinFiberParam (spinFamilyMap (spinFamilyOne u (spinRotatedRegular v sv r))) (spinFamilyMap (spinFamilyOne u v)) := by
  let v' := spinRotatedRegular v sv r
  apply (spinFamilyOne_params u v').trans
  apply SpinFiberParam.trans _ (spinFamilyOne_params u v).symm
  let e := Equiv.sumCongr (Equiv.refl (SpinFamilyDomain I)) (Equiv.addRight (r:OrientationCircle))
  refine ⟨e,?_⟩
  rintro (x|t) <;> rfl

omit [T2Space Y] in
theorem spinRotateTwo_param (u : I→RegularSpinCurve Y) (v w : RegularSpinCurve Y)
    (sv : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter v.map))
    (sw : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter w.map)) (r s : ℝ) :
    SpinFiberParam (spinFamilyMap (spinFamilyTwo u (spinRotatedRegular v sv r) (spinRotatedRegular w sw s)))
      (spinFamilyMap (spinFamilyTwo u v w)) := by
  apply (spinFamilyTwo_params u _ _).trans
  apply SpinFiberParam.trans _ (spinFamilyTwo_params u v w).symm
  let e := Equiv.sumCongr (Equiv.refl (SpinFamilyDomain I))
    (Equiv.sumCongr (Equiv.addRight (r:OrientationCircle)) (Equiv.addRight (s:OrientationCircle)))
  refine ⟨e,?_⟩
  rintro (x|(t|t)) <;> rfl

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.GoodOrdinarySpinFamily.after_surgery
