import TwoAxisHelicoid.PaperGoodFamilyTransport
import TwoAxisHelicoid.PaperSplitWithUnchangedTrace

/-! Splitting a marked ordinary crossing preserves every induction hypothesis
for a complete finite multicurve as well as its genuine corrected spin value. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Bundle
open scoped Topology ContDiff Manifold BigOperators
variable {I J Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
variable (E : Y → Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
    [∀ b,Module ℝ (E b)] [∀ b,IsScalarTower ℝ ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y:=Y)) (hμ : IsSurfaceSpinSquare E μ)

def correctedFamilySpin [Fintype I] (u : I→RegularSpinCurve Y) : ZMod 2 :=
  spinFamilyValue E μ hμ u + ((spinCurveMultipleImage (spinFamilyMap u)).ncard:ZMod 2)

structure OrdinarySpinFamilyStep [Fintype I] [Fintype J] (u : I→RegularSpinCurve Y) (w : J→RegularSpinCurve Y) : Prop where
  good : GoodOrdinarySpinFamily w
  homology : spinFamilyH1 u=spinFamilyH1 w
  count : (spinCurveMultipleImage (spinFamilyMap w)).ncard+1=(spinCurveMultipleImage (spinFamilyMap u)).ncard
  spin : correctedFamilySpin E μ hμ u=correctedFamilySpin E μ hμ w

theorem spin_fiber_two_of_no_triple {X Z : Type} {A : X→Z} (no : ∀ x y z,spinNoTripleAt A x y z)
    {a b : X} (ab : a≠b) (eq : A a=A b) (q : X) (hq : A q=A a) : q=a ∨ q=b := by
  by_cases h : q=a
  · exact Or.inl h
  by_cases h' : q=b
  · exact Or.inr h'
  exact (no a b q ab (Ne.symm h) (Ne.symm h') eq hq.symm).elim

theorem marked_ordinary_spin_family_split [Fintype I] (D : I→RegularSpinCurve Y) (u : RegularSpinCurve Y)
    (good : GoodOrdinarySpinFamily (spinFamilyOne D u)) (s : ℝ) (hs : s∈Ioo (0:ℝ) 1)
    (hit : circleRealParameter u.map 0=circleRealParameter u.map s) :
    ∃ v w : RegularSpinCurve Y,OrdinarySpinFamilyStep E μ hμ (spinFamilyOne D u) (spinFamilyTwo D v w) := by
  let P := spinFamilyMap D
  let A := spinSumMap P u.map
  let old := spinFamilyOne D u
  let f := circleRealParameter u.map
  let g := fun t : ℝ=>f (t+s)
  let c := chartAt ℂ (f 0)
  have oldP := spinFamilyOne_params D u
  have finite : (spinCurveMultipleImage A).Finite := oldP.multipleImage ▸ good.finite
  have no : ∀ x y z,spinNoTripleAt A x y z := oldP.symm.noTriple good.ordinary
  have nh : ((0:ℝ):OrientationCircle)≠(s:OrientationCircle) := by
    intro h
    have z : (0:ℝ)∈Ico (0:ℝ) (0+1) := by norm_num
    have s0 : s∈Ico (0:ℝ) (0+1) := ⟨hs.1.le,by linarith [hs.2]⟩
    exact hs.1.ne ((AddCircle.coe_eq_coe_iff_of_mem_Ico (p:=(1:ℝ)) z s0).mp h)
  have unique := spin_fiber_two_of_no_triple no (a:=Sum.inr ((0:ℝ):OrientationCircle))
    (b:=Sum.inr (s:OrientationCircle)) (fun h=>nh (Sum.inr.inj h)) hit
  have away (z : SpinFamilyDomain I) (h : P z=u.map (spinCircleParameter 0)) : False := by
    rcases unique (Sum.inl z) h with e|e <;> cases e
  have fiber (q : OrientationCircle) (h : u.map q=u.map 0) : q=0 ∨ q=(s:OrientationCircle) := by
    have eq := unique (Sum.inr q) (show A (Sum.inr q)=A (Sum.inr ((0:ℝ):OrientationCircle)) by simpa [A,spinSumMap] using h)
    simpa only [AddCircle.coe_zero] using eq.imp Sum.inr.inj Sum.inr.inj
  have shift : deriv (c ∘ g) 0=deriv (c ∘ f) s := by
    change deriv (fun t=>(c ∘ f) (t+s)) 0=_
    rw [deriv_comp_add_const,zero_add]
  have tr : crossingDeterminant (deriv (c ∘ f) 0) (deriv (c ∘ g) 0)≠0 := by
    rw [shift]
    apply good.transverse none none 0 s _ hit
    exact fun h=>nh (congrArg (fun q : SpinFamilyDomain (Option I)=>q.2) h)
  obtain ⟨_,_,v,w,_,_,sv,sw,_,_,cl,remove,count,sp,_,clean,trace⟩ :=
    paper_split_with_unchanged_trace P E μ hμ u (good.smooth none) s hs hit fiber away finite no ⊤ (by trivial) tr
  let new := spinFamilyTwo D v w
  have newP := spinFamilyTwo_params D v w
  have smooth : ∀ j,ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter (new j).map) := by
    rintro (_|(_|i))
    · exact sv
    · exact sw
    · exact good.smooth (some i)
  have gn := good.after_surgery smooth oldP newP (f 0) remove clean trace
  refine ⟨v,w,⟨gn,?_,?_,?_⟩⟩
  · rw [spinFamilyH1_one,spinFamilyH1_two,cl]
    abel
  · rw [oldP.multipleImage,newP.multipleImage]
    exact count
  · unfold correctedFamilySpin
    rw [spinFamilyValue_one,spinFamilyValue_two,oldP.multipleImage,newP.multipleImage]
    change _ = _ + ((spinCurveMultipleImage (Sum.elim (⇑P) (Sum.elim (⇑v.map) (⇑w.map)))).ncard:ZMod 2)
    linear_combination sp

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.marked_ordinary_spin_family_split
