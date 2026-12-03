import TwoAxisHelicoid.PaperNearestDiskPushOffTransverse
import TwoAxisHelicoid.PaperSingleSheetUniformNormalSeparation
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology InnerProductSpace
open scoped Topology Manifold ContDiff RealInnerProductSpace
noncomputable section

/-- A single true immersed disk covers ALL sufficiently nearby original
surface points when its boundary stays far away and short real normal
segments cannot return to that surface. A closest point in the closed
disk is forced to be an interior point. -/
theorem physical_nearby_points_covered_by_single_normal_separated_disk
    {M:Type*} (X:M→E3) (N:M→E3) (p:ℂ→M) (x:E3) (d ρ r:ℝ)
    (dp:0<d) (rp:0<ρ) (scale:4*ρ≤r)
    (sep:∀ u q:M,∀ t:ℝ,dist (X u) x<r → t≠0 → |t|<r → X q≠X u+t • N u)
    (continuous:ContinuousOn (X ∘ p) (closedBall 0 d))
    (diff:∀ z∈ball 0 d,DifferentiableAt ℝ (X ∘ p) z)
    (rank:∀ z∈ball 0 d,Injective (fderiv ℝ (X ∘ p) z))
    (unit:∀ z∈ball 0 d,‖N (p z)‖=1)
    (orth:∀ z∈ball 0 d,∀ v:ℂ,⟪N (p z),fderiv ℝ (X ∘ p) z v⟫_ℝ=0)
    (center:dist (X (p 0)) x<ρ) (boundary:∀ z∈sphere (0:ℂ) d,4*ρ≤dist (X (p z)) x) :
    ∀ q:M,dist (X q) x<ρ → ∃ z∈ball (0:ℂ) d,X (p z)=X q := by
  intro q near
  let Y:=X ∘ p
  let D:=closedBall (0:ℂ) d
  have z0:(0:ℂ)∈D:=mem_closedBall_self dp.le
  obtain ⟨z,zd,minim⟩:=(isCompact_closedBall (0:ℂ) d).exists_isMinOn ⟨0,z0⟩
    (show ContinuousOn (fun z=>dist (X q) (Y z)) D from fun z hz=>continuousWithinAt_const.dist (continuous z hz))
  have short:dist (X q) (Y z)<2*ρ:=by
    have m:=minim z0
    have tri:=dist_triangle (X q) x (Y 0)
    rw [dist_comm x (Y 0)] at tri
    change dist (Y 0) x<ρ at center
    change dist (X q) (Y z)≤dist (X q) (Y 0) at m
    linarith
  have zx:dist (Y z) x<3*ρ := by
    have tri:=dist_triangle (Y z) (X q) x;rw [dist_comm (Y z) (X q)] at tri;linarith
  have zi:z∈ball 0 d:=by
    apply mem_ball.mpr
    apply lt_of_le_of_ne (mem_closedBall.mp zd)
    intro e;have bz:=boundary z (mem_sphere.mpr e);change 4*ρ≤dist (Y z) x at bz;linarith
  have closest:∀ᶠ w in 𝓝 z,dist (X q) (Y z)≤dist (X q) (Y w):=by
    filter_upwards [isOpen_ball.mem_nhds zi] with w hw
    exact minim (ball_subset_closedBall hw)
  have signed:=nearest_disk_signed_normal (N:=N ∘ p) (q:=X q) (diff z zi) (rank z zi) (unit z zi) (orth z zi) closest
  refine ⟨z,zi,?_⟩
  by_contra notEq
  let t:=dist (X q) (Y z)
  have tp:0<t:=dist_pos.mpr (fun eq=>notEq eq.symm)
  have rx:dist (Y z) x<r:=by linarith
  have tr:t<r:=by dsimp [t];linarith
  rcases signed with pos|neg
  · exact sep (p z) q t rx tp.ne' (by rwa [abs_of_pos tp]) pos
  · apply sep (p z) q (-t) rx (neg_ne_zero.mpr tp.ne') (by rwa [abs_neg,abs_of_pos tp])
    rw [neg_smul]
    change X q=X (p z)+t • -N (p z) at neg
    rwa [smul_neg] at neg
end
end TwoAxisHelicoid.Paper
