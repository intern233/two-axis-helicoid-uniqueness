import TwoAxisHelicoid.JordanLoopFromJoinedArms
import TwoAxisHelicoid.JordanLocalSides
import TwoAxisHelicoid.TwoPositiveSidesGerm
import TwoAxisHelicoid.Vendor.Schoenflies.SimpleArc

namespace TwoAxisHelicoid
open Set Filter Topology
open scoped Topology

/-- A scalar obeying the Jordan boundary maximum principle cannot
have two nonpositive arms joined away from their common center inside
its negative set when both local sides contain positive points. The
Jordan loop used in the contradiction is explicitly constructed. -/
theorem no_negative_arc_joining_two_positive_sides
    {f : Schoenflies.Plane → ℝ} {A B P : Set Schoenflies.Plane}
    {z a b : Schoenflies.Plane}
    (boundaryMaximum : ∀ C : Set Schoenflies.Plane,
      Schoenflies.IsJordanCurve C → (∀ q∈C, f q≤0) →
        ∀ q∈Schoenflies.inside C, f q≤0)
    (armA : Schoenflies.IsArcBetween A z a) (armB : Schoenflies.IsArcBetween B z b)
    (meet : ∀ q∈A, q∈B → q=z) (armValues : ∀ q∈A∪B, f q≤0)
    (zero : f z=0) (sides : TwoPositiveSidesAt f (A∪B) z)
    (joining : Schoenflies.IsArcBetween P a b) (negative : ∀ q∈P, f q<0) : False := by
  have away : z∉P := fun member => (negative z member).ne zero
  obtain ⟨C,curve,zC,subset,W,wn,localEq⟩ := jordan_loop_of_joined_arms
    armA armB meet joining away
  have boundary : ∀ q∈C, f q≤0 := by
    intro q qC
    rcases subset qC with arm | path
    · exact armValues q arm
    · exact (negative q path).le
  obtain ⟨U,un,S,T,cover,inside,cs,ct,⟨s,sS,sp⟩,⟨t,tT,tp⟩⟩ := sides W wn
  have offS : S⊆Cᶜ := by
    intro q qS qC
    have point := inside (Or.inl qS)
    exact point.2 ((localEq q point.1).mp qC)
  have offT : T⊆Cᶜ := by
    intro q qT qC
    have point := inside (Or.inr qT)
    exact point.2 ((localEq q point.1).mp qC)
  have covering : (U∩W)\C⊆S∪T := by
    intro q hq
    apply cover
    exact ⟨hq.1.1,fun arm => hq.2 ((localEq q hq.1.2).mpr arm)⟩
  rcases jordan_local_sides_meet_inside curve zC (inter_mem un wn) covering
    cs ct offS offT sS tT with sInside | tInside
  · exact sp.not_ge (boundaryMaximum C curve boundary s sInside)
  · exact tp.not_ge (boundaryMaximum C curve boundary t tInside)

/-- The two negative arms belong to distinct actual connected
components of the negative set. Connectedness is converted into a
simple polygonal arc by the proved planar arc construction. -/
theorem negative_arms_distinct_components
    {f : Schoenflies.Plane → ℝ} (continuousF : Continuous f)
    {A B : Set Schoenflies.Plane} {z a b : Schoenflies.Plane}
    (boundaryMaximum : ∀ C : Set Schoenflies.Plane,
      Schoenflies.IsJordanCurve C → (∀ q∈C, f q≤0) →
        ∀ q∈Schoenflies.inside C, f q≤0)
    (armA : Schoenflies.IsArcBetween A z a) (armB : Schoenflies.IsArcBetween B z b)
    (meet : ∀ q∈A, q∈B → q=z) (armValues : ∀ q∈A∪B, f q≤0)
    (zero : f z=0) (sides : TwoPositiveSidesAt f (A∪B) z)
    (aNegative : f a<0) (bNegative : f b<0) :
    connectedComponentIn {q | f q<0} a≠connectedComponentIn {q | f q<0} b := by
  intro equal
  let U := {q | f q<0}
  let S := connectedComponentIn U a
  have openU : IsOpen U := isOpen_lt continuousF continuous_const
  have aS : a∈S := mem_connectedComponentIn aNegative
  have bS : b∈S := by
    change b∈connectedComponentIn {q | f q<0} a
    rw [equal]
    exact mem_connectedComponentIn bNegative
  have distinct : a≠b := by
    intro ab
    have az := meet a armA.right_mem (ab.symm ▸ armB.right_mem)
    exact aNegative.ne ((congrArg f az).trans zero)
  obtain ⟨P,sub,_,joining⟩ := Schoenflies.exists_simple_arc_of_isPreconnected
    openU.connectedComponentIn isPreconnected_connectedComponentIn aS bS distinct
  exact no_negative_arc_joining_two_positive_sides boundaryMaximum armA armB meet
    armValues zero sides joining (fun q hq => connectedComponentIn_subset U a (sub hq))

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.negative_arms_distinct_components
