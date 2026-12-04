import TwoAxisHelicoid.PaperRebasedRegularSpinCurve
import TwoAxisHelicoid.PaperSelfCrossingCorrectedSpin
import TwoAxisHelicoid.PaperOrdinaryDoublePointRepresentatives

/-! Select any actual ordinary crossing of an unbased closed curve; no marking or
special initial parameter and no bound on the genus are assumed. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Bundle
open scoped Topology ContDiff Manifold

theorem spinRotatedMap_multiple_image {Y : Type} [TopologicalSpace Y] (u : C(OrientationCircle,Y)) (r : ℝ) :
    spinCurveMultipleImage (spinRotatedMap u r) = spinCurveMultipleImage u := by
  ext p
  constructor
  · rintro ⟨a,b,ne,ha,hb⟩
    exact ⟨a+(r:OrientationCircle),b+(r:OrientationCircle),fun e=>ne (add_right_cancel e),ha,hb⟩
  · rintro ⟨a,b,ne,ha,hb⟩
    refine ⟨a-(r:OrientationCircle),b-(r:OrientationCircle),fun h=>ne (sub_left_inj.mp h),?_,?_⟩
    · change u (a-(r:OrientationCircle)+(r:OrientationCircle))=p
      rwa [sub_add_cancel]
    · change u (b-(r:OrientationCircle)+(r:OrientationCircle))=p
      rwa [sub_add_cancel]

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

omit [T2Space Y] [IsManifold 𝓘(ℂ) ω Y] in
theorem spinRotatedMap_selfTransverse (u : C(OrientationCircle,Y)) (tr : surfaceCurveSelfTransverse u) (r : ℝ) :
    surfaceCurveSelfTransverse (spinRotatedMap u r) := by
  intro a b ne eq
  let c := chartAt ℂ (circleRealParameter (spinRotatedMap u r) a)
  change crossingDeterminant (deriv (c ∘ circleRealParameter (spinRotatedMap u r)) a)
    (deriv (c ∘ circleRealParameter (spinRotatedMap u r)) b) ≠ 0
  rw [spinRotatedMap_deriv,spinRotatedMap_deriv]
  have d : ((a+r:ℝ):OrientationCircle)≠((b+r:ℝ):OrientationCircle) := by
    rw [AddCircle.coe_add,AddCircle.coe_add]
    exact fun h=>ne (add_right_cancel h)
  have oldEq := (spinRotatedMap_parameter u r a).symm.trans (eq.trans (spinRotatedMap_parameter u r b))
  change crossingDeterminant (deriv (chartAt ℂ (circleRealParameter (spinRotatedMap u r) a) ∘ circleRealParameter u) _)
    (deriv (chartAt ℂ (circleRealParameter (spinRotatedMap u r) a) ∘ circleRealParameter u) _)≠0
  rw [spinRotatedMap_parameter]
  exact tr (a+r) (b+r) d oldEq

theorem paper_unmarked_ordinary_self_crossing_reduction
    (E : Y → Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
    [∀ b,Module ℝ (E b)] [∀ b,IsScalarTower ℝ ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y:=Y)) (hμ : IsSurfaceSpinSquare E μ)
    (u : RegularSpinCurve Y) (hu : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter u.map))
    (oldTr : surfaceCurveSelfTransverse u.map) (p : Y)
    (ordinary : ∃ a b : OrientationCircle,a≠b ∧ u.map a=p ∧ u.map b=p ∧ ∀ q,u.map q=p → q=a ∨ q=b) :
    ∃ w₁ w₂ : RegularSpinCurve Y,
      let M := spinCurveMultipleImage (Sum.elim (⇑w₁.map) (⇑w₂.map))
      ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter w₁.map) ∧
      ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter w₂.map) ∧
      geometricCircleHomologyClass u.map=geometricCircleHomologyClass w₁.map+geometricCircleHomologyClass w₂.map ∧
      M = spinCurveMultipleImage u.map \ {p} ∧ M.ncard+1 = (spinCurveMultipleImage u.map).ncard ∧
      u.spinValue E μ hμ + ((spinCurveMultipleImage u.map).ncard:ZMod 2) =
        w₁.spinValue E μ hμ + w₂.spinValue E μ hμ + (M.ncard:ZMod 2) := by
  obtain ⟨a,b,ne,va,vb,fiber⟩ := ordinary
  obtain ⟨r,rfl⟩ := QuotientAddGroup.mk_surjective a
  obtain ⟨s,hs,mark⟩ := positive_time_between_circle_parameters ne
  let w := spinRotatedRegular u hu r
  let f := circleRealParameter w.map
  let g := fun t : ℝ=>f (t+s)
  let c := chartAt ℂ (f 0)
  have hw : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ f := spinRotatedMap_smooth hu r
  have z : w.map 0=p := by
    change u.map (0+(r:OrientationCircle))=p
    rwa [zero_add]
  have ev : f 0=p := by change w.map ((0:ℝ):OrientationCircle)=p;simpa only [AddCircle.coe_zero] using z
  have es : f s=p := by change u.map ((s:OrientationCircle)+(r:OrientationCircle))=p;rwa [mark]
  have not0 : ((0:ℝ):OrientationCircle)≠(s:OrientationCircle) := by
    intro h
    have same : (r:OrientationCircle)=b := by simpa [←h] using mark
    exact ne same
  have fib (q : OrientationCircle) (eq : w.map q=w.map 0) : q=0 ∨ q=(s:OrientationCircle) := by
    rcases fiber (q+(r:OrientationCircle)) (eq.trans z) with h|h
    · left
      exact add_right_cancel (show q+(r:OrientationCircle)=0+(r:OrientationCircle) by simpa using h)
    · exact Or.inr (add_right_cancel (h.trans mark.symm))
  have sh : deriv (c ∘ g) 0 = deriv (c ∘ f) s := by
    change deriv (fun t=> (c ∘ f) (t+s)) 0=_
    rw [deriv_comp_add_const,zero_add]
  have tr : crossingDeterminant (deriv (c ∘ f) 0) (deriv (c ∘ g) 0)≠0 := by
    rw [sh]
    exact spinRotatedMap_selfTransverse u.map oldTr r 0 s not0 (ev.trans es.symm)
  have mult : spinCurveMultipleImage w.map=spinCurveMultipleImage u.map := spinRotatedMap_multiple_image _ _
  have fin := multipleImage_finite_of_circle_double_pairs u.map (selfTransverse_regular_circle_has_finite_double_pairs u hu oldTr)
  obtain ⟨_,_,w₁,w₂,_,_,s₁,s₂,_,_,hclass,hset,hcard,hspin⟩ := paper_self_crossing_preserves_corrected_spin E μ hμ w hw
    s hs (ev.trans es.symm) fib (mult ▸ fin) ⊤ (by trivial) tr
  have tan := spinRotatedRegular_tangentClass u hu r
  have base := congrArg (geometricSingularH1Map (nonzeroTangentProjection (Y:=Y))) tan
  have cls : geometricCircleHomologyClass w.map=geometricCircleHomologyClass u.map := by
    simpa only [RegularSpinCurve.tangentClass,regularCurveTangentH1_projection] using base
  have spin : w.spinValue E μ hμ=u.spinValue E μ hμ := by
    rw [w.spin_eq_character E μ hμ,u.spin_eq_character E μ hμ,tan]
  rw [mult,ev] at hset
  rw [mult] at hcard
  rw [spin,mult] at hspin
  exact ⟨w₁,w₂,s₁,s₂,cls.symm.trans hclass,hset,hcard,hspin⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_unmarked_ordinary_self_crossing_reduction
