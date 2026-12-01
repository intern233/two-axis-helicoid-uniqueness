import TwoAxisHelicoid.LocalChartRadialArms
import TwoAxisHelicoid.RadialTwoPositiveSides
import TwoAxisHelicoid.NegativeArmsSeparation

namespace TwoAxisHelicoid
open Complex Set Filter Metric Topology
open scoped Topology

/-- Four alternating actual sign rays at a point give two distinct
global negative components under the proved Jordan boundary maximum
condition. Local and global surface coordinates may be different. -/
theorem alternating_rays_distinct_negative_components
    {f : Schoenflies.Plane → ℝ} (continuousF : Continuous f)
    (e : OpenPartialHomeomorph ℂ Schoenflies.Plane) {x : ℂ}
    {R α β θ φ : ℝ} (positive : 0<R) (source : closedBall x R⊆e.source)
    (ordered : α<β) (width : β<α+2*Real.pi)
    (theta : θ∈Ioo α β) (phi : φ∈Ioo β (α+2*Real.pi)) (zero : f (e x)=0)
    (negativeAlpha : ∀ r∈Ioo 0 R, f (e (complexRadialPoint x r α))<0)
    (positiveTheta : ∀ r∈Ioo 0 R, 0<f (e (complexRadialPoint x r θ)))
    (negativeBeta : ∀ r∈Ioo 0 R, f (e (complexRadialPoint x r β))<0)
    (positivePhi : ∀ r∈Ioo 0 R, 0<f (e (complexRadialPoint x r φ)))
    (boundaryMaximum : ∀ C : Set Schoenflies.Plane,
      Schoenflies.IsJordanCurve C → (∀ q∈C, f q≤0) →
        ∀ q∈Schoenflies.inside C, f q≤0) :
    connectedComponentIn {q | f q<0} (e (complexRadialPoint x (R/2) α))≠
      connectedComponentIn {q | f q<0} (e (complexRadialPoint x (R/2) β)) := by
  let r := R/2
  have rp : 0<r := by dsimp [r]; positivity
  have rR : r<R := by dsimp [r]; linarith
  have contained : closedBall x r⊆e.source :=
    (closedBall_subset_closedBall rR.le).trans source
  have center : x∈e.source := contained (mem_closedBall_self rp.le)
  let A := complexRadialArm x α r
  let B := complexRadialArm x β r
  have sourceArms : A∪B⊆e.source := by
    rintro q (hq | hq)
    · exact contained (complexRadialArm_subset_closedBall x α r hq)
    · exact contained (complexRadialArm_subset_closedBall x β r hq)
  have subRadius {s : ℝ} (hs : s∈Ioo 0 r) : s∈Ioo 0 R :=
    ⟨hs.1,hs.2.trans rR⟩
  have localSides : TwoPositiveSidesAt (f ∘ e) (A∪B) x :=
    radial_arms_two_positive_sides rp ordered width theta phi
      (fun s hs => positiveTheta s (subRadius hs))
      (fun s hs => positivePhi s (subRadius hs))
  have sides : TwoPositiveSidesAt f (e '' A∪e '' B) (e x) := by
    simpa only [image_union] using TwoPositiveSidesAt.map_chart e center sourceArms localSides
  have values : ∀ q∈e '' A∪e '' B, f q≤0 := by
    intro q member
    have armValue (ψ : ℝ)
        (negative : ∀ s∈Ioo 0 R, f (e (complexRadialPoint x s ψ))<0)
        (member : q∈e '' complexRadialArm x ψ r) : f q≤0 := by
      obtain ⟨p,⟨s,hs,rfl⟩,rfl⟩ := member
      by_cases atCenter : s=0
      · simp only [atCenter,complexRadialPoint_zero,zero,le_refl]
      · exact (negative s ⟨lt_of_le_of_ne hs.1 (fun equal => atCenter equal.symm),
          hs.2.trans_lt rR⟩).le
    rcases member with a | b
    · exact armValue α negativeAlpha a
    · exact armValue β negativeBeta b
  exact negative_arms_distinct_components continuousF boundaryMaximum
    (chart_radial_arm_isArcBetween e α rp contained)
    (chart_radial_arm_isArcBetween e β rp contained)
    (fun _ qa qb => chart_radial_arms_meet_at_center e contained ordered width qa qb)
    values zero sides (negativeAlpha r ⟨rp,rR⟩) (negativeBeta r ⟨rp,rR⟩)

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.alternating_rays_distinct_negative_components
