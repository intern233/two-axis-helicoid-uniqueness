import TwoAxisHelicoid.PaperMarkedFamilySplit
import TwoAxisHelicoid.PaperJoinWithUnchangedTrace

/-! Joining two marked components at an ordinary crossing also preserves all
finite-family invariants and decreases the actual number of multiple values. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Bundle
open scoped Topology ContDiff Manifold BigOperators
variable {I Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
variable (E : Y → Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
    [∀ b,Module ℝ (E b)] [∀ b,IsScalarTower ℝ ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y:=Y)) (hμ : IsSurfaceSpinSquare E μ)

theorem marked_ordinary_spin_family_join [Fintype I] (D : I→RegularSpinCurve Y) (u v : RegularSpinCurve Y)
    (good : GoodOrdinarySpinFamily (spinFamilyTwo D u v))
    (hit : circleRealParameter u.map 0=circleRealParameter v.map 0) :
    ∃ w : RegularSpinCurve Y, OrdinarySpinFamilyStep E μ hμ (spinFamilyTwo D u v) (spinFamilyOne D w) := by
  let P := spinFamilyMap D
  let A := spinSumMap P (spinPairCircleMap u.map v.map)
  let f := circleRealParameter u.map
  let g := circleRealParameter v.map
  let c := chartAt ℂ (f 0)
  have oldP := spinFamilyTwo_params D u v
  have finite : (spinCurveMultipleImage A).Finite := oldP.multipleImage ▸ good.finite
  have no : ∀ x y z,spinNoTripleAt A x y z := oldP.symm.noTriple good.ordinary
  let a : SpinFamilyDomain I ⊕ (OrientationCircle ⊕ OrientationCircle) := Sum.inr (Sum.inl ((0:ℝ):OrientationCircle))
  let b : SpinFamilyDomain I ⊕ (OrientationCircle ⊕ OrientationCircle) := Sum.inr (Sum.inr ((0:ℝ):OrientationCircle))
  have dist : a≠b := by intro e;exact Sum.inl_ne_inr (Sum.inr.inj e)
  have unique := spin_fiber_two_of_no_triple no (a:=a) (b:=b) dist hit
  have away (z : SpinFamilyDomain I) (h : P z=u.map (spinCircleParameter 0)) : False := by
    rcases unique (Sum.inl z) h with e|e <;> exact Sum.inl_ne_inr e
  have fiber₁ (q : OrientationCircle) (h : u.map q=u.map 0) : q=0 := by
    have eq : A (Sum.inr (Sum.inl q))=A a := by simpa [A,spinSumMap,spinPairCircleMap,a] using h
    rcases unique _ eq with e|e
    · simpa only [AddCircle.coe_zero] using Sum.inl.inj (Sum.inr.inj e)
    · exact (Sum.inl_ne_inr (Sum.inr.inj e)).elim
  have fiber₂ (q : OrientationCircle) (h : v.map q=u.map 0) : q=0 := by
    have eq : A (Sum.inr (Sum.inr q))=A a := by simpa [A,spinSumMap,spinPairCircleMap,a] using h
    rcases unique _ eq with e|e
    · exact (Sum.inr_ne_inl (Sum.inr.inj e)).elim
    · simpa only [AddCircle.coe_zero] using Sum.inr.inj (Sum.inr.inj e)
  have tr : crossingDeterminant (deriv (c ∘ f) 0) (deriv (c ∘ g) 0)≠0 := by
    apply good.transverse none (some none) 0 0 _ hit
    intro h
    have eq := congrArg (fun q : SpinFamilyDomain (Option (Option I))=>q.1) h
    cases eq
  obtain ⟨_,_,w,_,_,_,sw,_,cl,remove,count,sp,_,clean,trace⟩ := paper_join_with_unchanged_trace P E μ hμ
    u v (good.smooth none) (good.smooth (some none)) hit fiber₁ fiber₂ away finite no ⊤ (by trivial) tr
  let new := spinFamilyOne D w
  have newP := spinFamilyOne_params D w
  have sm : ∀ j,ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter (new j).map) := by
    rintro (_|i)
    · exact sw
    · exact good.smooth (some (some i))
  have gn := good.after_surgery sm oldP newP (f 0) remove clean trace
  refine ⟨w,⟨gn,?_,?_,?_⟩⟩
  · rw [spinFamilyH1_one,spinFamilyH1_two,cl]
    abel
  · rw [oldP.multipleImage,newP.multipleImage]
    exact count
  · unfold correctedFamilySpin
    rw [spinFamilyValue_one,spinFamilyValue_two,oldP.multipleImage,newP.multipleImage]
    linear_combination sp

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.marked_ordinary_spin_family_join
