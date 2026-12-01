import TwoAxisHelicoid.ConnectedPlanarFrontier
import TwoAxisHelicoid.MarkedExteriorComponent
import Mathlib.Topology.Order.IntermediateValue

namespace TwoAxisHelicoid
open Set Topology

/-- The connected-frontier argument uses simple connectedness, rather
than any differentiability or regular-value assertion. -/
theorem simply_connected_open_frontier {X : Type*} [TopologicalSpace X]
    [NormalSpace X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    {W : Set X} (op : IsOpen W) (inside : IsPreconnected W)
    (outside : IsPreconnected Wᶜ) : IsPreconnected (frontier W) := by
  classical
  let π : ℝ → AddCircle (1:ℝ) := (↑)
  have cp := AddCircle.isCoveringMap_coe (1:ℝ)
  have zero : π 0=0 := rfl
  have one : π 1=0 := AddCircle.coe_period (1:ℝ)
  apply (isPreconnected_iff_subset_of_fully_disjoint_closed isClosed_frontier).mpr
  intro u v cu cv sub dis
  by_contra! bad
  obtain ⟨x,xb,xv⟩ := Set.not_subset.mp bad.2
  obtain ⟨y,yb,yu⟩ := Set.not_subset.mp bad.1
  obtain ⟨h,h0,h1,_⟩ := exists_continuous_zero_one_of_isClosed cu cv dis
  have boundary (z : X) (hz : z∈frontier W) : π (h z)=0 := by
    rcases sub hz with hu | hv
    · exact (congrArg π (h0 hu)).trans zero
    · exact (congrArg π (h1 hv)).trans one
  let f : C(X,AddCircle (1:ℝ)) := ⟨fun z => if z∈W then π (h z) else 0,
    Continuous.if boundary (cp.continuous.comp h.continuous) continuous_const⟩
  have onCl (z : X) (hz : z∈closure W) : f z=π (h z) := by
    by_cases w : z∈W
    · simp only [f,ContinuousMap.coe_mk,ite_eq_left w]
    · change (if z∈W then π (h z) else 0)=_
      rw [ite_eq_right w,boundary z ⟨hz,fun hi => w (interior_subset hi)⟩]
  have off (z : X) (hz : z∈Wᶜ) : f z=0 := ite_eq_right hz
  have xout : x∈Wᶜ := op.interior_eq ▸ xb.2
  have yout : y∈Wᶜ := op.interior_eq ▸ yb.2
  obtain ⟨g,⟨gx,lift⟩,_⟩ := cp.existsUnique_continuousMap_lifts f x 0
    (zero.trans (off x xout).symm)
  have eq (z : X) : π (g z)=f z := congrFun lift z
  have xu : x∈u := (sub xb).resolve_right xv
  have yv : y∈v := (sub yb).resolve_left yu
  have on := cp.eqOn_of_comp_eqOn inside.closure g.continuous.continuousOn
    h.continuous.continuousOn (fun z hz => (eq z).trans (onCl z hz))
    (frontier_subset_closure xb) (gx.trans (h0 xu).symm)
  have constant := cp.constOn_of_comp outside g.continuous.continuousOn
    (fun a ha b hb => (eq a).trans
      ((off a ha).trans ((off b hb).symm.trans (eq b).symm))) yout xout
  have both := (h1 yv).symm.trans
    ((on (frontier_subset_closure yb)).symm.trans (constant.trans gx))
  exact one_ne_zero (show (1:ℝ)=0 from both)

/-- Filling complementary components creates no new frontier away
from the frontier of the original open set. -/
theorem frontier_fillAwayFrom_subset {X : Type*} [TopologicalSpace X]
    [LocallyConnectedSpace X] {U : Set X} (op : IsOpen U) (p : X) :
    frontier (fillAwayFrom p U)⊆frontier U := by
  let C := connectedComponentIn Uᶜ p
  intro z hz
  have zC : z∈C := by
    have outside : z∉fillAwayFrom p U := (isOpen_fillAwayFrom op).interior_eq ▸ hz.2
    exact not_not.mp outside
  have zNotU : z∉U := connectedComponentIn_subset Uᶜ p zC
  refine ⟨?_,fun hi => zNotU (interior_subset hi)⟩
  by_contra notClosure
  let N := connectedComponentIn (closure U)ᶜ z
  have openN : IsOpen N := isClosed_closure.isOpen_compl.connectedComponentIn
  have zN : z∈N := mem_connectedComponentIn notClosure
  have subN : N⊆C := by
    have sub : N⊆Uᶜ := (connectedComponentIn_subset (closure U)ᶜ z).trans
      (compl_subset_compl.mpr subset_closure)
    have toComponent := isPreconnected_connectedComponentIn.subset_connectedComponentIn zN sub
    change N⊆connectedComponentIn Uᶜ p
    rw [connectedComponentIn_eq zC]
    exact toComponent
  obtain ⟨w,wn,wf⟩ := mem_closure_iff.mp hz.1 N openN zN
  exact wf (subN wn)

/-- The boundary of a component of an open set lies on that set's
boundary. Local connectedness supplies an open component at a
hypothetical boundary point still inside the set. -/
theorem frontier_open_component_subset {X : Type*} [TopologicalSpace X]
    [LocallyConnectedSpace X] {U : Set X} (op : IsOpen U) (p : X) :
    frontier (connectedComponentIn U p)⊆frontier U := by
  let A := connectedComponentIn U p
  intro z hz
  have inClosure : z∈closure U := closure_mono (connectedComponentIn_subset U p) hz.1
  refine ⟨inClosure,?_⟩
  intro inside
  have zU : z∈U := interior_subset inside
  let N := connectedComponentIn U z
  have zN : z∈N := mem_connectedComponentIn zU
  obtain ⟨w,wn,wa⟩ := mem_closure_iff.mp hz.1 N op.connectedComponentIn zN
  have same : N=A := (connectedComponentIn_eq wn).trans (connectedComponentIn_eq wa).symm
  have zA : z∈A := same ▸ zN
  exact hz.2 (op.connectedComponentIn.interior_eq.symm ▸ zA)

theorem preconnected_meets_frontier {X : Type*} [TopologicalSpace X]
    {S W : Set X} (connected : IsPreconnected S) (op : IsOpen W)
    {x y : X} (xS : x∈S) (yS : y∈S) (xW : x∈W) (yW : y∉W) :
    ∃ z∈S, z∈frontier W := by
  by_contra! no
  have avoid : S∩(closure W∩Wᶜ)=∅ := Set.eq_empty_iff_forall_notMem.mpr
    (fun z hz => no z hz.1 ⟨hz.2.1,fun hi => hz.2.2 (interior_subset hi)⟩)
  have cover : S⊆closure W∪Wᶜ := by
    intro z hz
    by_cases zw : z∈W
    · exact Or.inl (subset_closure zw)
    · exact Or.inr zw
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp connected
      (closure W) Wᶜ isClosed_closure op.isClosed_compl cover avoid with all | all
  · exact no y yS ⟨all yS,fun hi => yW (interior_subset hi)⟩
  · exact all xS xW

/-- A continuous two-scalar crossing principle. Distinct negative
components joined in two ways, one crossing the first zero set only
below the second zero and the other only above it, force an actual
common zero. The proof constructs a connected separating frontier;
it assumes neither regular level curves nor an intersection parity
statement. -/
theorem simply_connected_two_scalar_crossing {X : Type*} [TopologicalSpace X]
    [NormalSpace X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    {f g : X → ℝ} (continuousF : Continuous f) (continuousG : Continuous g)
    {x y : X} (xNegative : f x<0) (_yNegative : f y<0)
    (separate : connectedComponentIn {z | f z<0} x≠
      connectedComponentIn {z | f z<0} y)
    (lower : JoinedIn {z | f z=0 → g z<0} x y)
    (upper : JoinedIn {z | f z=0 → 0<g z} x y) :
    ∃ z, f z=0 ∧ g z=0 := by
  let U := {z : X | f z<0}
  let A := connectedComponentIn U x
  have openU : IsOpen U := isOpen_lt continuousF continuous_const
  have openA : IsOpen A := openU.connectedComponentIn
  have xA : x∈A := mem_connectedComponentIn xNegative
  have yNotA : y∉A := fun member => separate (connectedComponentIn_eq member)
  let W := fillAwayFrom y A
  have openW : IsOpen W := isOpen_fillAwayFrom openA
  have connectedW : IsConnected W := fillAwayFrom_isConnected yNotA openA
    ⟨⟨x,xA⟩,isPreconnected_connectedComponentIn⟩ (fun _ _ => openW.connectedComponentIn)
  have complement : IsPreconnected Wᶜ := by
    simpa only [W,fillAwayFrom,compl_compl] using
      (isPreconnected_connectedComponentIn : IsPreconnected (connectedComponentIn Aᶜ y))
  have connectedBoundary := simply_connected_open_frontier openW connectedW.isPreconnected complement
  have xW : x∈W := subset_fillAwayFrom y A xA
  have yW : y∉W := fun member => member (mem_connectedComponentIn yNotA)
  have boundary : ∀ z∈frontier W, f z=0 := by
    intro z hz
    have inFrontier := frontier_open_component_subset openU x (frontier_fillAwayFrom_subset openA y hz)
    have closureSub : closure U⊆{q | f q≤0} := closure_minimal
      (fun q hq => (show f q<0 from hq).le) (isClosed_le continuousF continuous_const)
    have nonpos : f z≤0 := closureSub inFrontier.1
    have nonneg : 0≤f z := le_of_not_gt (fun negative =>
      inFrontier.2 (openU.interior_eq.symm ▸ negative))
    exact le_antisymm nonpos nonneg
  obtain ⟨γ,hγ⟩ := lower
  obtain ⟨η,hη⟩ := upper
  obtain ⟨a,⟨s,rfl⟩,aBoundary⟩ := preconnected_meets_frontier
    (isPreconnected_range γ.continuous) openW ⟨0,γ.source⟩ ⟨1,γ.target⟩ xW yW
  obtain ⟨b,⟨t,rfl⟩,bBoundary⟩ := preconnected_meets_frontier
    (isPreconnected_range η.continuous) openW ⟨0,η.source⟩ ⟨1,η.target⟩ xW yW
  have aNegative := hγ s (boundary (γ s) aBoundary)
  have bPositive := hη t (boundary (η t) bBoundary)
  obtain ⟨z,zBoundary,zero⟩ := connectedBoundary.intermediate_value₂ aBoundary bBoundary
    continuousG.continuousOn continuousOn_const aNegative.le bPositive.le
  exact ⟨z,boundary z zBoundary,zero⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.simply_connected_two_scalar_crossing
