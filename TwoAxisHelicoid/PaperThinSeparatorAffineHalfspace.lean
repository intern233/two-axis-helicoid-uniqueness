import TwoAxisHelicoid.NormalPlaneProjectionIsomorphism
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic
namespace TwoAxisHelicoid.Paper
open Set Function Metric Filter Topology
open scoped Topology RealInnerProductSpace
local notation "E3" => EuclideanSpace ℝ (Fin 3)
noncomputable section

/-- A connected surface patch disjoint from a flat graph stays in one
affine halfspace. The position and normal of the halfspace are derived
from the actual graph, with displacement controlled by its height. -/
theorem connected_patch_one_side_of_thin_graph {P : Type*} [TopologicalSpace P]
    {S : Set P} (connected : IsPreconnected S) {X : P → E3} (smoothX : ContinuousOn X S)
    {V : E3} (unit : ‖V‖=1) {G : normalReferencePlane V → E3} {r h : ℝ}
    (ct : ContinuousOn G (ball 0 r))
    (right : ∀ u∈ball (0:normalReferencePlane V) r,
      (normalReferencePlane V).orthogonalProjectionOnto (G u-G 0)=u)
    (height : ∀ u∈ball (0:normalReferencePlane V) r,|⟪V,G u-G 0⟫|≤h)
    (projIn : ∀ x∈S,(normalReferencePlane V).orthogonalProjectionOnto (X x-G 0)∈ball 0 r)
    (apart : ∀ x∈S,∀ u∈ball (0:normalReferencePlane V) r,X x≠G u) :
    ∃ n : E3, (n=V ∨ n= -V) ∧ ∀ x∈S,-h<⟪X x-G 0,n⟫ := by
  let proj := (normalReferencePlane V).orthogonalProjectionOnto
  let u := fun x => proj (X x-G 0)
  let d := fun x => ⟪V,X x-G (u x)⟫
  have cu : ContinuousOn u S := proj.continuous.comp_continuousOn (smoothX.sub continuousOn_const)
  have cd : ContinuousOn d S := continuousOn_const.inner (smoothX.sub (ct.comp cu projIn))
  have nz x (hx : x∈S) : d x≠0 := by
    intro hz
    have eq : proj (X x-G 0)=proj (G (u x)-G 0) := (right _ (projIn x hx)).symm
    have he := congrArg (Subtype.val : normalReferencePlane V → E3) eq
    simp only [proj,normalReferencePlane_projection unit,fixedNormalProjection_apply,projectedTangentVelocity] at he
    have innerEq : ⟪X x-G 0,V⟫=⟪G (u x)-G 0,V⟫ := by
      change ⟪V,X x-G (u x)⟫=0 at hz
      rw [real_inner_comm,inner_sub_left,sub_eq_zero] at hz
      rw [inner_sub_left,inner_sub_left,hz]
    rw [innerEq] at he
    exact apart x hx (u x) (projIn x hx) (by simpa only [sub_left_inj] using he)
  have posOrNeg : (∀ x∈S,0<d x) ∨ (∀ x∈S,d x<0) := by
    by_contra fail
    push Not at fail
    obtain ⟨⟨x,hx,ex⟩,⟨y,hy,ey⟩⟩ := fail
    obtain ⟨q,hq,e⟩ := connected.intermediate_value hx hy cd (show 0 ∈ Icc (d x) (d y) from ⟨ex,ey⟩)
    exact nz q hq e
  have add x : ⟪X x-G 0,V⟫=d x+⟪V,G (u x)-G 0⟫ := by
    rw [real_inner_comm]
    simp only [d,inner_sub_right]
    ring
  rcases posOrNeg with pos|neg
  · refine ⟨V,Or.inl rfl,?_⟩
    intro x hx
    rw [add]
    linarith [(abs_le.mp (height _ (projIn x hx))).1,pos x hx]
  · refine ⟨-V,Or.inr rfl,?_⟩
    intro x hx
    rw [inner_neg_right,add]
    linarith [(abs_le.mp (height _ (projIn x hx))).2,neg x hx]

/-- The graph tangency offset yields the point and affine half-space
appearing literally in the one-sided curvature estimate. -/
theorem positive_halfspace_of_tangent_bound {P : Type*} {S : Set P} {X : P → E3}
    {o n : E3} {h : ℝ} (unit : ‖n‖=1)
    (bound : ∀ x∈S,-h<⟪X x-o,n⟫) :
    ∀ x∈S,0<⟪X x-(o-h • n),n⟫ := by
  intro x hx
  rw [show X x-(o-h • n)=X x-o+h • n by abel,inner_add_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq,unit]
  linarith [bound x hx]
end
end TwoAxisHelicoid.Paper
