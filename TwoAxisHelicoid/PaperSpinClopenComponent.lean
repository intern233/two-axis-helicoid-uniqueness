import TwoAxisHelicoid.PaperLocalToGlobalNullSpin
import TwoAxisHelicoid.PaperHomologyLoopGeneration

noncomputable section
namespace TwoAxisHelicoid.Paper
open Classical Set Topology TopologicalSpace CategoryTheory Convexity
open scoped Topology Simplicial BigOperators

variable {X : Type} [TopologicalSpace X] [LocallyConnectedSpace X]

def spinComponentOpen (x : X) : Opens X := ⟨connectedComponent x,isOpen_connectedComponent⟩

abbrev SpinOpenComponent (X : Type) [TopologicalSpace X] [LocallyConnectedSpace X] :=
  range (spinComponentOpen (X:=X))

def spinComponentAt (x : X) : SpinOpenComponent X := ⟨spinComponentOpen x,mem_range_self x⟩

theorem mem_spinComponentAt (x : X) : x ∈ (spinComponentAt x).1 := mem_connectedComponent

theorem spinComponentAt_eq_of_mem (V : SpinOpenComponent X) {x : X} (hx : x∈V.1) :
    spinComponentAt x = V := by
  obtain ⟨W,⟨w,rfl⟩⟩ := V
  exact Subtype.ext (Opens.ext (connectedComponent_eq hx).symm)

theorem spinComponentOpen_connected (V : SpinOpenComponent X) : ConnectedSpace V.1 := by
  obtain ⟨W,⟨w,rfl⟩⟩ := V
  exact isConnected_iff_connectedSpace.mp isConnected_connectedComponent

def spinComponentBase (V : SpinOpenComponent X) : V.1 :=
  ⟨V.2.choose,by exact (congrArg (fun W : Opens X=>V.2.choose∈W) V.2.choose_spec).mp mem_connectedComponent⟩

def spinComponentRetract (V : SpinOpenComponent X) : C(X,V.1) := by
  classical
  let f : X→X := fun x=>if x∈V.1 then x else spinComponentBase V
  have fc : Continuous f := by
    obtain ⟨w,hw⟩ := V.2
    have closed : IsClosed (V.1 : Set X) := by rw [←hw];exact isClosed_connectedComponent
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases h : x∈V.1
    · apply continuousAt_id.congr_of_eventuallyEq
      filter_upwards [V.1.isOpen.mem_nhds h] with t ht
      exact ite_eq_left ht
    · apply (continuousAt_const : ContinuousAt (fun _ : X=>(spinComponentBase V : X)) x).congr_of_eventuallyEq
      filter_upwards [closed.isOpen_compl.mem_nhds h] with t ht
      exact ite_eq_right ht
  have mem (x : X) : f x∈V.1 := by by_cases h : x∈V.1 <;> simp [f,h,(spinComponentBase V).2]
  exact ⟨fun x=>⟨f x,mem x⟩,fc.subtype_mk mem⟩

theorem spinComponentRetract_apply (V : SpinOpenComponent X) (x : X) :
    (spinComponentRetract V x : X) = if x∈V.1 then x else (spinComponentBase V : X) := by
  classical
  rfl

theorem spinEdgeComponent (σ : spinSimplex X 1) (t : StdSimplex ℝ (Fin 2)) :
    spinComponentAt (σ t)=spinComponentAt (σ (.single 0)) := by
  apply spinComponentAt_eq_of_mem
  apply (isPreconnected_range σ.continuous).subset_connectedComponent (mem_range_self (.single 0))
  exact mem_range_self t

def spinComponentEndo (V : SpinOpenComponent X) : C(X,X) :=
  (⟨Subtype.val,continuous_subtype_val⟩ : C(V.1,X)).comp (spinComponentRetract V)

theorem spinComponentEdge (V : SpinOpenComponent X) (σ : spinSimplex X 1) :
    singularEdgeClass ((spinComponentEndo V).comp σ) =
      if V=spinComponentAt (σ (.single 0)) then singularEdgeClass σ else 0 := by
  classical
  by_cases h : V=spinComponentAt (σ (.single 0))
  · rw [ite_eq_left h]
    apply congrArg singularEdgeClass
    ext t
    change (spinComponentRetract V (σ t) : X)=σ t
    rw [spinComponentRetract_apply,ite_eq_left]
    rw [h,←spinEdgeComponent σ t]
    exact mem_spinComponentAt _
  · rw [ite_eq_right h]
    have eq : (spinComponentEndo V).comp σ = ContinuousMap.const _ (spinComponentBase V : X) := by
      ext t
      change (spinComponentRetract V (σ t) : X)=_
      rw [spinComponentRetract_apply,ite_eq_right]
      · rfl
      · exact fun ht=>h ((spinComponentAt_eq_of_mem V ht).symm.trans (spinEdgeComponent σ t))
    rw [eq]
    exact generalPathEdgeClass_refl _

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinComponentEdge
