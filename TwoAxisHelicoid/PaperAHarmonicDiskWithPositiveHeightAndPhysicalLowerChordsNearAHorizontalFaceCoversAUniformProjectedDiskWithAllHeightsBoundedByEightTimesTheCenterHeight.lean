import TwoAxisHelicoid.PaperEveryOpenProjectedAnalyticDiskInASpatialSlabFillsTheEntirePlanarBallGivenByItsPhysicalRimChordMinusTheSlabWidth
import TwoAxisHelicoid.PaperHarmonicLowPlaqueChords
import TwoAxisHelicoid.PaperABilipschitzDiskWhoseImageHasConstantPhysicalHeightCoversAnEntireHorizontalDiskWithRadiusGivenByItsBoundaryChords
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology ContDiff

/-- Harnack converts a positive height into small height-chord distortion
on a fixed inner disk. Invariance of domain then covers a projection disk
without requiring a priori normal control or a bound on the opposite face. -/
theorem a_positive_harmonic_height_small_at_the_center_of_a_true_disk_with_a_uniform_lower_spatial_chord_gives_a_whole_projected_disk_with_height_at_most_eight_times_its_seed
    (X:ℂ→E3)(g:ℂ→ℝ){n:E3}(un:‖n‖=1){R d m:ℝ}(rp:0<R)(dp:0<d)(dr:d≤R/4)(mp:0 < m)
    (harm:HarmonicOnNhd g (ball 0 R))(pos:∀u∈ball (0:ℂ) R,0<g u)(ct:ContinuousOn X (closedBall 0 d))
    (curved:∀u∈closedBall (0:ℂ) d,∀v∈closedBall (0:ℂ) d,m*dist u v≤dist (X u) (X v))
    (height:∀u∈closedBall (0:ℂ) d,∀v∈closedBall (0:ℂ) d,|inner ℝ n (X u)-inner ℝ n (X v)|=|g u-g v|)
    (small:64*g 0/R ≤ m/2):
    let P:=concentrationPlaneProjection un
    ∀z∈ball (P (X 0)) (m*d/2),∃u∈ball (0:ℂ) d,P (X u)=z ∧ g u≤8*g 0 := by
  intro P
  let f:=P ∘ X
  obtain ⟨size,lip⟩:=positive_harmonic_disk_quarter_height_chords rp harm pos
  have inn:closedBall (0:ℂ) d⊆closedBall 0 (R/4):=closedBall_subset_closedBall dr
  have lower(u:ℂ)(hu:u∈closedBall 0 d)(v:ℂ)(hv:v∈closedBall 0 d):m/2*dist u v≤dist (f u) (f v):=by
    have a:=the_distance_between_two_spatial_samples_is_at_most_their_orthogonal_projected_chord_plus_their_absolute_height_difference un (X u) (X v)
    rw [height u hu v hv] at a
    have h:=(lip v (inn hv) u (inn hu)).trans (mul_le_mul_of_nonneg_right small dist_nonneg)
    change _≤dist (concentrationPlaneProjection un (X u)) (concentrationPlaneProjection un (X v))
    linarith only [a,h,curved u hu v hv]
  have inj:InjOn f (ball 0 d):=by
    intro u hu v hv eq
    apply dist_le_zero.mp
    have lo:=lower u (ball_subset_closedBall hu) v (ball_subset_closedBall hv)
    rw [eq,dist_self] at lo
    exact nonpos_of_mul_nonpos_right lo (half_pos mp)
  have rim(u:ℂ)(onrim:u∈sphere (0:ℂ) d):m*d/2≤dist (f u) (f 0):=by
    have a:=lower u (sphere_subset_closedBall onrim) 0 (mem_closedBall_self dp.le)
    rw [mem_sphere.mp onrim] at a
    linarith only [a]
  have cover:=a_continuous_injected_disk_contains_every_point_closer_to_its_center_than_its_entire_rim f dp (show 0 < m*d/2 by positivity)
    (P.continuous.comp_continuousOn ct) inj rim
  intro z near
  obtain ⟨u,hu,eq⟩:=cover near
  exact ⟨u,hu,eq,size u (inn (ball_subset_closedBall hu))⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_positive_harmonic_height_small_at_the_center_of_a_true_disk_with_a_uniform_lower_spatial_chord_gives_a_whole_projected_disk_with_height_at_most_eight_times_its_seed
