import TwoAxisHelicoid.AdditiveEndLift
import Mathlib.Topology.FiberBundle.Basic
import Mathlib.Topology.Homotopy.Lifting

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology
open scoped Topology

private structure PrimitiveConstant where
  value : ℂ
private instance : TopologicalSpace PrimitiveConstant := ⊥
private instance : DiscreteTopology PrimitiveConstant := ⟨rfl⟩

/-- On a once-punctured torus, local primitives with locally constant differences glue
on the complement of the two generator loops. No end conformal model is used. -/
theorem marked_end_glue_local_primitives {ι : Type*} (L : PeriodPair)
    (U : ι → Set (PuncturedPeriodTorus L)) (op : ∀ i, IsOpen (U i))
    (index : PuncturedPeriodTorus L → ι) (cover : ∀ x, x∈U (index x))
    (f : ι → PuncturedPeriodTorus L → ℂ)
    (overlap : ∀ i j x, x∈U i∩U j → ∀ᶠ y in 𝓝 x, f i y-f j y=f i x-f j x) :
    ∃ F : ↥((puncturedGeneratorCore L)ᶜ) → ℂ,
      ∀ i x, x.1∈U i → ∀ᶠ y in 𝓝 x, F y-f i y.1=F x-f i x.1 := by
  let B := PuncturedPeriodTorus L
  let C : FiberBundleCore ι B PrimitiveConstant := {
    baseSet := U
    isOpen_baseSet := op
    indexAt := index
    mem_baseSet_at := cover
    coordChange := fun i j x v => ⟨v.value+(f i x-f j x)⟩
    coordChange_self := by intro i x hx v; cases v; simp
    continuousOn_coordChange := by
      intro i j p hp
      apply ContinuousAt.continuousWithinAt
      apply continuousAt_const.congr_of_eventuallyEq
      have same := (continuous_fst.continuousAt (x := p)).tendsto.eventually (overlap i j p.1 hp.1)
      have fiber : ∀ᶠ q : B × PrimitiveConstant in 𝓝 p, q.2=p.2 :=
        continuous_snd.continuousAt.tendsto.eventually (isOpen_discrete ({p.2} : Set PrimitiveConstant) |>.mem_nhds rfl)
      filter_upwards [same,fiber] with q h hq
      change PrimitiveConstant.mk (q.2.value+(f i q.1-f j q.1))=PrimitiveConstant.mk (p.2.value+(f i p.1-f j p.1))
      rw [h,hq]
    coordChange_comp := by intro i j k x hx v; congr 1; ring }
  have cov : IsCoveringMap C.proj := FiberBundle.isCoveringMap
  let sh (a : ℂ) (v : C.TotalSpace) : C.TotalSpace := ⟨v.1,⟨v.2.value+a⟩⟩
  have shift_cont (a : ℂ) : Continuous (sh a) := by
    rw [continuous_iff_continuousAt]
    intro x
    let i := index x.1
    let T := C.localTriv i
    have hx : x∈T.source := (C.mem_localTriv_source i x).mpr (cover x.1)
    have hy : sh a x∈T.source := (C.mem_localTriv_source i _).mpr (cover x.1)
    have hT := T.continuousAt hx
    let trans : PrimitiveConstant → PrimitiveConstant := fun v => ⟨v.value+a⟩
    have he (w : C.TotalSpace) : T (sh a w)=((T w).1,trans (T w).2) := by
      refine Prod.ext ?_ ?_
      · rfl
      change PrimitiveConstant.mk ((w.2.value+a)+(f (index w.1) w.1-f i w.1)) =
        PrimitiveConstant.mk ((w.2.value+(f (index w.1) w.1-f i w.1))+a)
      congr 1; abel
    have hproj : ContinuousAt (fun w => T (sh a w)) x :=
      (hT.fst.prodMk ((continuous_of_discreteTopology (f := trans)).continuousAt.comp hT.snd)).congr_of_eventuallyEq
        (Eventually.of_forall he)
    apply (ContinuousAt.comp (f := fun w : C.TotalSpace => T (sh a w))
      (T.toOpenPartialHomeomorph.symm.continuousAt (T.map_source hy)) hproj).congr_of_eventuallyEq
    filter_upwards [T.open_source.mem_nhds hx] with w hw
    exact (T.toOpenPartialHomeomorph.left_inv
      ((C.mem_localTriv_source i (sh a w)).mpr ((C.mem_localTriv_source i w).mp hw))).symm
  let shift (a : ℂ) : C(C.TotalSpace,C.TotalSpace) := ⟨sh a,shift_cont a⟩
  have pr (a : ℂ) (x : C.TotalSpace) : C.proj (shift a x)=C.proj x := rfl
  have cm (a b : ℂ) (x : C.TotalSpace) : shift a (shift b x)=shift b (shift a x) := by
    change (⟨x.1,⟨(x.2.value+b)+a⟩⟩ : C.TotalSpace) = ⟨x.1,⟨(x.2.value+a)+b⟩⟩
    rw [add_right_comm]
  have tr (x y : C.TotalSpace) (h : C.proj x=C.proj y) : ∃ a, shift a x=y := by
    rcases x with ⟨x,⟨u⟩⟩
    rcases y with ⟨y,⟨v⟩⟩
    change x=y at h
    subst y
    exact ⟨v-u,by change (⟨x,⟨u+(v-u)⟩⟩ : C.TotalSpace)=⟨x,⟨v⟩⟩;
                   exact congrArg (fun t : ℂ => (⟨x,⟨t⟩⟩ : C.TotalSpace)) (show u+(v-u)=v by abel)⟩
  obtain ⟨s,base⟩ := punctured_torus_additive_end_section L C.proj cov shift pr cm tr
    (⟨puncturedTorusCenter L,⟨0⟩⟩ : C.TotalSpace) rfl
  let F := fun x => f (index (s x).1) (s x).1+(s x).2.value
  refine ⟨F,?_⟩
  intro i x hx
  let T := C.localTriv i
  have source : s x∈T.source := (C.mem_localTriv_source i _).mpr (by change (s x).1∈U i; rw [show (s x).1=x.1 from base x]; exact hx)
  have cont : ContinuousAt (fun y => (T (s y)).2) x :=
    continuous_snd.continuousAt.comp (T.continuousAt source |>.comp s.continuous.continuousAt)
  have hc : ∀ᶠ y in 𝓝 x, (T (s y)).2=(T (s x)).2 :=
    cont.tendsto.eventually ((isOpen_discrete ({(T (s x)).2} : Set PrimitiveConstant)).mem_nhds rfl)
  have form (y : ↥((puncturedGeneratorCore L)ᶜ)) : (T (s y)).2.value=F y-f i y.1 := by
    change (s y).2.value+(f (index (s y).1) (s y).1-f i (s y).1)=f (index (s y).1) (s y).1+(s y).2.value-f i y.1
    rw [show (s y).1=y.1 from base y]
    abel
  filter_upwards [hc] with y hy
  exact (form y).symm.trans ((congrArg PrimitiveConstant.value hy).trans (form x))

end TwoAxisHelicoid.Paper
