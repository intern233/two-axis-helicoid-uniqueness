import TwoAxisHelicoid.PaperAHarmonicDiskWithPositiveHeightAndPhysicalLowerChordsNearAHorizontalFaceCoversAUniformProjectedDiskWithAllHeightsBoundedByEightTimesTheCenterHeight
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Metric Filter Topology InnerProductSpace
open scoped RealInnerProductSpace Topology
/-- The exact projected inverse through the center is continuous and remains between half and twice its initial positive height. Its projection radius does not depend inDisk that height. -/
theorem a_uniformly_chord_bounded_minimal_disk_admits_an_exact_projected_section_with_two_sided_excess_control_above_any_affine_face
    (X:ℂ→E3)(c:ℝ){n:E3}(un:‖n‖=1){R m:ℝ}(rp:0<R)(mp:0 < m)
    (ct:ContinuousOn X (closedBall 0 R))
    (chord:∀u∈closedBall (0:ℂ) R,∀v∈closedBall (0:ℂ) R,m*dist u v≤dist (X u) (X v)):
    let h:=fun z=>inner ℝ n (X z)-c
    let P:=concentrationPlaneProjection un
    let d:=R/256
    HarmonicOnNhd h (ball 0 R)→(∀z∈ball (0:ℂ) R,0<h z)→64*h 0/R≤ m/2→
    ∃T:C(ball (P (X 0)) (m*d/2),ℂ),T ⟨P (X 0),mem_ball_self (by positivity)⟩=0 ∧
      ∀z,T z∈closedBall 0 d ∧ P (X (T z))=z.val ∧ h 0/2≤h (T z) ∧ h (T z)≤2*h 0:=by
  intro h P d harmonic pos small
  have dp:0<d:=by dsimp only [d];positivity
  have dr:d≤R/4:=by dsimp only [d];linarith
  have sub:closedBall (0:ℂ) d⊆closedBall 0 R:=closedBall_subset_closedBall (by linarith)
  have sub4:closedBall (0:ℂ) d⊆closedBall 0 (R/4):=closedBall_subset_closedBall dr
  have hp:0<h 0:=pos _ (mem_ball_self rp)
  have slope:= (positive_harmonic_disk_quarter_height_chords rp harmonic pos).2
  have lower(u:ℂ)(hu:u∈closedBall (0:ℂ) d)(v:ℂ)(hv:v∈closedBall (0:ℂ) d):
      m/2*dist u v≤dist (P (X u)) (P (X v)):=by
    have tri:=the_distance_between_two_spatial_samples_is_at_most_their_orthogonal_projected_chord_plus_their_absolute_height_difference un (X u) (X v)
    have height:|h u-h v|≤ m/2*dist u v:=(slope v (sub4 hv) u (sub4 hu)).trans (mul_le_mul_of_nonneg_right small dist_nonneg)
    have heights : inner ℝ n (X u)-inner ℝ n (X v)=h u-h v:=by dsimp [h];ring
    rw [heights] at tri
    linarith only [tri,height,chord u (sub hu) v (sub hv)]
  let f:closedBall (0:ℂ) d→ℂ:=fun u=>P (X u)
  have fc:Continuous f:=P.continuous.comp (continuousOn_iff_continuous_domRestrict.mp (ct.mono sub))
  have fi:Injective f:=by
    intro u v uv
    have lo:=lower u u.property v v.property
    change f u=f v at uv
    change _≤dist (f u) (f v) at lo
    rw [uv,dist_self] at lo
    exact Subtype.ext (dist_le_zero.mp (nonpos_of_mul_nonpos_right lo (half_pos mp)))
  have emb:=(fc.isClosedEmbedding fi).isEmbedding
  let V:=ball (P (X 0)) (m*d/2)
  have cov(z:V):∃u:closedBall (0:ℂ) d,f u=z.val:=by
    obtain ⟨u,ub,eq,_⟩:=a_positive_harmonic_height_small_at_the_center_of_a_true_disk_with_a_uniform_lower_spatial_chord_gives_a_whole_projected_disk_with_height_at_most_eight_times_its_seed X h un rp dp dr mp harmonic pos (ct.mono sub) (fun u hu v hv=>chord _ (sub hu) _ (sub hv)) (fun u _ v _=>by dsimp only [h];ring) small z z.property
    exact ⟨⟨u,ball_subset_closedBall ub⟩,eq⟩
  choose g hg using cov
  have gc:Continuous g:=emb.continuous_iff.mpr (by simpa only [Function.comp_def,hg] using (continuous_subtype_val:Continuous (Subtype.val:V→ℂ)))
  let T:C(V,ℂ):=⟨fun z=>(g z).val,continuous_subtype_val.comp gc⟩
  let ctr:V:=⟨P (X 0),mem_ball_self (by positivity)⟩
  refine ⟨T,congrArg Subtype.val (fi (show f (g ctr)=f ⟨0,mem_closedBall_self dp.le⟩ from hg ctr)),?_⟩
  intro z
  have inDisk:(T z)∈closedBall (0:ℂ) d:=(g z).property
  refine ⟨inDisk,hg z,?_⟩
  have near:=slope 0 (mem_closedBall_self (by positivity)) (T z) (sub4 inDisk)
  have coeff:0≤64*h 0/R:=by positivity
  have estimate:=near.trans (mul_le_mul_of_nonneg_left (mem_closedBall.mp inDisk) coeff)
  have ratio:(64*h 0/R)*d=h 0/4:=by dsimp only [d];field_simp;ring
  rw [ratio] at estimate
  exact ⟨by linarith only [(abs_le.mp estimate).1,hp],by linarith only [(abs_le.mp estimate).2,hp]⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_uniformly_chord_bounded_minimal_disk_admits_an_exact_projected_section_with_two_sided_excess_control_above_any_affine_face

