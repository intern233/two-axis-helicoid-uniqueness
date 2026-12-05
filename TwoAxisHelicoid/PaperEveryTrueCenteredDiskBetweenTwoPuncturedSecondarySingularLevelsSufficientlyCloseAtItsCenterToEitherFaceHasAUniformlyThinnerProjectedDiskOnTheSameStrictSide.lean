import TwoAxisHelicoid.PaperAHarmonicDiskWithPositiveHeightAndPhysicalLowerChordsNearAHorizontalFaceCoversAUniformProjectedDiskWithAllHeightsBoundedByEightTimesTheCenterHeight
import TwoAxisHelicoid.PaperEveryCenteredMaterialDiskThroughTwoOrderedSecondarySingularLevelsStaysStrictlyBetweenThemAndPerScaleCurvatureControlGivesUniformProportionalPhysicalChordRadii
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology ContDiff

theorem CenteredOriginalLimitDisk.either_face_of_a_strict_height_slab_controls_a_whole_projected_disk_through_the_same_original_limit_patch
    {s:PaperSurface}{p:ℕ→s.carrier}{b:ℕ→ℝ}{l:Ultrafilter ℕ}(Q:CenteredOriginalLimitDisk s p b l)
    {n:E3}(un:‖n‖=1){lo hi h d m:ℝ}(face:h=lo ∨ h=hi)(dp:0<d)(dr:d≤Q.radius/4)(mp:0 < m):
    let F:=fun z=>coordinateToEuclidean (Q.position z)
    let H:=fun y:E3=>inner ℝ n y
    let P:=concentrationPlaneProjection un
    (∀v∈ball (0:ℂ) Q.radius,H (F v)∈Ioo lo hi) →
    (∀u∈closedBall (0:ℂ) d,∀v∈closedBall (0:ℂ) d,m*dist u v≤dist (F u) (F v)) →
    64*|H (F 0)-h|/Q.radius ≤ m/2 →
    ∀z∈ball (P (F 0)) (m*d/2),∃u∈ball (0:ℂ) d,P (F u)=z ∧ |H (F u)-h|≤8*|H (F 0)-h| := by
  intro F H P inband chords near
  have sub:closedBall (0:ℂ) d⊆ball 0 Q.radius:=closedBall_subset_ball (by linarith only [dr,Q.positive])
  have zero:(0:ℂ)∈ball 0 Q.radius:=mem_ball_self Q.positive
  have hh:HarmonicOnNhd (fun u=>H (F u)) (ball 0 Q.radius):=fun z hz=>(Q.harmonic z hz).comp_CLM ((innerSL ℝ n).comp coordinateToEuclidean)
  have ct:ContinuousOn F (closedBall 0 d):=(coordinateToEuclidean.continuous.comp_continuousOn Q.analytic.continuousOn).mono sub
  rcases face with lface|hface
  · subst h
    let g:=fun u=>H (F u)-lo
    have pos(v:ℂ)(hv:v∈ball 0 Q.radius):0<g v:=sub_pos.mpr (inband v hv).1
    have hg(v:ℂ)(hv:v∈ball 0 Q.radius):|H (F v)-lo|=g v:=abs_of_pos (pos v hv)
    rw [hg 0 zero] at near
    have applyDisk:=a_positive_harmonic_height_small_at_the_center_of_a_true_disk_with_a_uniform_lower_spatial_chord_gives_a_whole_projected_disk_with_height_at_most_eight_times_its_seed
      F g un Q.positive dp dr mp (fun v hv=>(hh v hv).sub (harmonicAt_const _)) pos ct chords
      (by intro u _ v _;dsimp only [g,H];rw [sub_sub_sub_cancel_right]) near
    intro z inball
    obtain ⟨u,hu,sh,small⟩:=applyDisk z inball
    exact ⟨u,hu,sh,by rw [hg _ (sub (ball_subset_closedBall hu)),hg 0 zero];exact small⟩
  · subst h
    let g:=fun u=>hi-H (F u)
    have pos(v:ℂ)(hv:v∈ball 0 Q.radius):0<g v:=sub_pos.mpr (inband v hv).2
    have hg(v:ℂ)(hv:v∈ball 0 Q.radius):|H (F v)-hi|=g v:=by rw [abs_sub_comm];exact abs_of_pos (pos _ hv)
    rw [hg 0 zero] at near
    have applyDisk:=a_positive_harmonic_height_small_at_the_center_of_a_true_disk_with_a_uniform_lower_spatial_chord_gives_a_whole_projected_disk_with_height_at_most_eight_times_its_seed
      F g un Q.positive dp dr mp (fun v hv=>(harmonicAt_const _).sub (hh v hv)) pos ct chords
      (by intro u _ v _;dsimp only [g,H];rw [sub_sub_sub_cancel_left,abs_sub_comm]) near
    intro z inball
    obtain ⟨u,hu,sh,small⟩:=applyDisk z inball
    exact ⟨u,hu,sh,by rw [hg _ (sub (ball_subset_closedBall hu)),hg 0 zero];exact small⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.CenteredOriginalLimitDisk.either_face_of_a_strict_height_slab_controls_a_whole_projected_disk_through_the_same_original_limit_patch
