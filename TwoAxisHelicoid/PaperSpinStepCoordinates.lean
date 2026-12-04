import TwoAxisHelicoid.PaperMarkedFamilyJoin

/-! Changing labels and initial times of components preserves the actual
homology and the spin data of each crossing-resolution step. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology Bundle
open scoped Topology ContDiff Manifold BigOperators
variable {I J K Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
variable (E : Y → Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
    [∀ b,Module ℝ (E b)] [∀ b,IsScalarTower ℝ ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y:=Y)) (hμ : IsSurfaceSpinSquare E μ)

omit [T2Space Y] in
theorem OrdinarySpinFamilyStep.transport_input [Fintype I] [Fintype J] [Fintype K]
    {u : I→RegularSpinCurve Y} {old : J→RegularSpinCurve Y} {w : K→RegularSpinCurve Y}
    (step : OrdinarySpinFamilyStep E μ hμ old w)
    (param : SpinFiberParam (spinFamilyMap old) (spinFamilyMap u))
    (hclass : spinFamilyH1 old=spinFamilyH1 u)
    (value : spinFamilyValue E μ hμ old=spinFamilyValue E μ hμ u) :
    OrdinarySpinFamilyStep E μ hμ u w := by
  have corrected : correctedFamilySpin E μ hμ old=correctedFamilySpin E μ hμ u := by
    simp only [correctedFamilySpin,value,param.multipleImage]
  exact ⟨step.good,hclass.symm.trans step.homology,step.count.trans (congrArg Set.ncard param.multipleImage),
    corrected.symm.trans step.spin⟩

omit [T2Space Y] in
theorem spinFamilyValue_reindex [Fintype I] [Fintype J] (u : I→RegularSpinCurve Y) (e : J ≃ I) :
    spinFamilyValue E μ hμ (u ∘ e)=spinFamilyValue E μ hμ u :=
  Fintype.sum_equiv e _ _ (fun _=>rfl)

omit [T2Space Y] in
theorem spinRotatedRegular_values (u : RegularSpinCurve Y)
    (hu : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter u.map)) (r : ℝ) :
    let w := spinRotatedRegular u hu r
    geometricCircleHomologyClass w.map=geometricCircleHomologyClass u.map ∧ w.spinValue E μ hμ=u.spinValue E μ hμ := by
  intro w
  have tan := spinRotatedRegular_tangentClass u hu r
  have base := congrArg (geometricSingularH1Map (nonzeroTangentProjection (Y:=Y))) tan
  constructor
  · simpa only [RegularSpinCurve.tangentClass,regularCurveTangentH1_projection] using base
  · rw [w.spin_eq_character E μ hμ,u.spin_eq_character E μ hμ,tan]

theorem unmarked_ordinary_spin_family_split [Fintype I] (D : I→RegularSpinCurve Y) (u : RegularSpinCurve Y)
    (good : GoodOrdinarySpinFamily (spinFamilyOne D u)) {a b : OrientationCircle} (ne : a≠b) (hit : u.map a=u.map b) :
    ∃ v w : RegularSpinCurve Y,OrdinarySpinFamilyStep E μ hμ (spinFamilyOne D u) (spinFamilyTwo D v w) := by
  obtain ⟨r,rfl⟩ := QuotientAddGroup.mk_surjective a
  obtain ⟨s,hs,mark⟩ := positive_time_between_circle_parameters ne
  let hu := good.smooth none
  let u' := spinRotatedRegular u hu r
  have re := spinRotateOne_param D u hu r
  have smooth : ∀ i,ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter (spinFamilyOne D u' i).map) := by
    rintro (_|i)
    · exact spinRotatedMap_smooth hu r
    · exact good.smooth (some i)
  have h' : circleRealParameter u'.map 0=circleRealParameter u'.map s := by
    change u.map (((0:ℝ):OrientationCircle)+(r:OrientationCircle))=u.map ((s:OrientationCircle)+(r:OrientationCircle))
    simpa only [AddCircle.coe_zero,zero_add,mark] using hit
  obtain ⟨v,w,step⟩ := marked_ordinary_spin_family_split E μ hμ D u' (good.transport smooth re) s hs h'
  obtain ⟨base,val⟩ := spinRotatedRegular_values E μ hμ u hu r
  refine ⟨v,w,step.transport_input E μ hμ re ?_ ?_⟩
  · simp only [spinFamilyH1_one,u',base]
  · simp only [spinFamilyValue_one,u',val]

theorem unmarked_ordinary_spin_family_join [Fintype I] (D : I→RegularSpinCurve Y) (u v : RegularSpinCurve Y)
    (good : GoodOrdinarySpinFamily (spinFamilyTwo D u v)) {a b : OrientationCircle} (hit : u.map a=v.map b) :
    ∃ w : RegularSpinCurve Y,OrdinarySpinFamilyStep E μ hμ (spinFamilyTwo D u v) (spinFamilyOne D w) := by
  obtain ⟨r,rfl⟩ := QuotientAddGroup.mk_surjective a
  obtain ⟨s,rfl⟩ := QuotientAddGroup.mk_surjective b
  let hu := good.smooth none
  let hv := good.smooth (some none)
  let u' := spinRotatedRegular u hu r
  let v' := spinRotatedRegular v hv s
  have re := spinRotateTwo_param D u v hu hv r s
  have smooth : ∀ i,ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter (spinFamilyTwo D u' v' i).map) := by
    rintro (_|(_|i))
    · exact spinRotatedMap_smooth hu r
    · exact spinRotatedMap_smooth hv s
    · exact good.smooth (some (some i))
  have h' : circleRealParameter u'.map 0=circleRealParameter v'.map 0 := by
    change u.map (((0:ℝ):OrientationCircle)+(r:OrientationCircle))=v.map (((0:ℝ):OrientationCircle)+(s:OrientationCircle))
    simpa only [AddCircle.coe_zero,zero_add] using hit
  obtain ⟨w,step⟩ := marked_ordinary_spin_family_join E μ hμ D u' v' (good.transport smooth re) h'
  obtain ⟨base,val⟩ := spinRotatedRegular_values E μ hμ u hu r
  obtain ⟨base',val'⟩ := spinRotatedRegular_values E μ hμ v hv s
  refine ⟨w,step.transport_input E μ hμ re ?_ ?_⟩
  · simp only [spinFamilyH1_two,u',v',base,base']
  · simp only [spinFamilyValue_two,u',v',val,val']

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.unmarked_ordinary_spin_family_join
