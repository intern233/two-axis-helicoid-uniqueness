import TwoAxisHelicoid.HelicoidTangentBallSlabs

namespace TwoAxisHelicoid
open Set Metric Topology
open scoped RealInnerProductSpace

/-- Weak positional convergence to the helicoid gives a fixed positive
scale at which every far ball lies in an arbitrarily thin slab. The
reference point and normal are those of the actual helicoid. The center
may be moved anywhere in a small open ball, allowing a later independent
choice of a transverse cutting sphere. No tangent or curvature control
of the approaching set is assumed. -/
theorem approaching_helicoid_fixed_scale_thin_balls
    {S : Set HelicoidEuclideanSpace}
    (asymptote : ApproachesSetAtInfinity S euclideanHelicoidSet)
    {β : ℝ} (positive : 0<β) :
    ∃ r B : ℝ, 0<r ∧ r≤1/100 ∧
      ∀ x∈S, B≤‖x‖ → ∃ p∈euclideanHelicoidSet,
        ∃ n : HelicoidEuclideanSpace, ‖n‖=1 ∧
          (∀ q∈euclideanHelicoidSet, |⟪q-p,n⟫|≤dist q p^2) ∧ dist x p<r^2 ∧
          ∀ c : HelicoidEuclideanSpace, dist c p<r^2 →
            dist x c<r ∧ dist x c<r/50 ∧ ∀ y∈S∩closedBall c (2*r),
              |⟪y-c,n⟫|≤β*r ∧ |⟪y-p,n⟫|≤β*r := by
  let r := min β 1/100
  have rp : 0<r := by dsimp [r]; positivity
  have small : r≤1/100 := by
    dsimp [r]
    nlinarith [min_le_right β (1:ℝ)]
  have beta : 100*r≤β := by
    dsimp [r]
    nlinarith [min_le_left β (1:ℝ)]
  have r2 : r^2≤r/100 := by
    nlinarith [mul_le_mul_of_nonneg_right small rp.le]
  have thin : 18*r^2≤β*r := by
    nlinarith [mul_le_mul_of_nonneg_right beta rp.le,sq_nonneg r]
  obtain ⟨b,near⟩ := asymptote (r^2) (sq_pos_of_pos rp)
  refine ⟨r,b+4*r,rp,small,?_⟩
  intro x hx far
  obtain ⟨p,ph,xp⟩ := near x hx (by linarith)
  obtain ⟨n,unit,chord⟩ := euclidean_helicoid_chord_normal_bound p ph
  refine ⟨p,ph,n,unit,chord,xp,?_⟩
  intro c cp
  have xc : dist x c<r := by
    linarith [dist_triangle x p c,dist_comm p c]
  have veryNear : dist x c<r/50 := by
    linarith [dist_triangle x p c,dist_comm p c]
  refine ⟨xc,veryNear,?_⟩
  rintro y ⟨ys,yb⟩
  have yc : dist y c≤2*r := mem_closedBall.mp yb
  have yfar : b≤‖y‖ := by
    have xy : dist x y≤3*r := by
      linarith [dist_triangle x c y,dist_comm c y]
    have normdiff := norm_sub_norm_le x y
    rw [← dist_eq_norm] at normdiff
    linarith
  obtain ⟨q,qh,yq⟩ := near y ys yfar
  have qp : dist q p≤4*r := by
    linarith [dist_triangle q y p,dist_triangle y c p,dist_comm q y]
  have middle : |⟪q-p,n⟫|≤(4*r)^2 :=
    (chord q qh).trans ((sq_le_sq₀ dist_nonneg (by positivity)).mpr qp)
  have first : |⟪y-q,n⟫|≤r^2 := by
    calc
      _ ≤ ‖y-q‖*‖n‖ := abs_real_inner_le_norm _ _
      _ ≤ r^2 := by rw [unit,mul_one,← dist_eq_norm]; exact yq.le
  have last : |⟪p-c,n⟫|≤r^2 := by
    calc
      _ ≤ ‖p-c‖*‖n‖ := abs_real_inner_le_norm _ _
      _ ≤ r^2 := by rw [unit,mul_one,← dist_eq_norm,dist_comm p c]; exact cp.le
  have atReference : |⟪y-p,n⟫|≤17*r^2 := by
    calc
      _ = |⟪y-q,n⟫+⟪q-p,n⟫| := by
        rw [← inner_add_left,show (y-q)+(q-p)=y-p by abel]
      _ ≤ |⟪y-q,n⟫|+|⟪q-p,n⟫| := abs_add_le _ _
      _ ≤ 17*r^2 := by nlinarith
  have atCenter : |⟪y-c,n⟫|≤18*r^2 := by
    calc
      _ = |⟪y-p,n⟫+⟪p-c,n⟫| := by
        rw [← inner_add_left,show (y-p)+(p-c)=y-c by abel]
      _ ≤ |⟪y-p,n⟫|+|⟪p-c,n⟫| := abs_add_le _ _
      _ ≤ 18*r^2 := by linarith
  exact ⟨atCenter.trans thin,atReference.trans (by nlinarith [sq_nonneg r])⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.approaching_helicoid_fixed_scale_thin_balls
