import TwoAxisHelicoid.PaperEveryMissingSingularHeightForcesAGenuineOneSidedSingularEndpointAtABoundedPhysicalDistance
import TwoAxisHelicoid.PaperSingleFlatDiskCurvature

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- Any full flat plane sufficiently close to a nonzero singularity has a
singularity in its own height, within a fixed multiple of the height difference.
The estimate also gives a proportional window at every starting point. -/
theorem every_nearby_full_flat_level_of_an_arbitrary_original_blowdown_has_a_genuine_singularity_at_a_controlled_distance_from_the_original_one
    (s:PaperSurface){a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(sh:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V):
    ∃C:ℝ,1≤C ∧ ∀{n:E3}{c:ℝ},IsFlatBlowdownPlane A n c →
      ∀o∈S,o≠0 → C*|c-inner ℝ o n|<‖o‖ →
        ∃w∈S,inner ℝ w n=c ∧ dist w o≤C*|c-inner ℝ o n| := by
  obtain ⟨ε,ep,_,estimate⟩:=raw_single_flat_disk_controls_all_rescaled_curvatures s A finer sh regular hits outside
  let G:ℝ:=8/ε
  have gp:0<G:=div_pos (by norm_num) ep
  let C:ℝ:=12*G+1
  have c1:1≤C:=by dsimp [C];linarith
  refine ⟨C,c1,?_⟩
  intro n c flat o so _ small
  let d:=|c-inner ℝ o n|
  by_cases same:c=inner ℝ o n
  · exact ⟨o,so,same.symm,by simp [same]⟩
  have dp:0<d:=abs_pos.mpr (sub_ne_zero.mpr same)
  let y:=o+(c-inner ℝ o n) • n
  have yc:inner ℝ y n=c:=by
    simp only [y,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,flat.1,one_pow,mul_one]
    ring
  have dy:dist y o=d:=by
    rw [dist_eq_norm,show y-o=(c-inner ℝ o n) • n by dsimp [y];abel,norm_smul,Real.norm_eq_abs,flat.1,mul_one]
  let r:=G*d
  have rp:0<r:=mul_pos gp dp
  have rad:12*r+d=C*d:=by dsimp [r,C];ring
  have origin:‖o‖≤d+‖y‖:=by simpa only [dist_zero_right,dist_comm o y,dy] using dist_triangle o y 0
  have room:12*r<‖y‖:=by change C*d<‖o‖ at small;linarith only [rad,origin,small]
  have threshold:ε*r/4=2*d:=by dsimp [r,G];field_simp;ring
  by_contra! no
  have avoid:∀w∈closedBall y (12*r),inner ℝ w n=c → w∉S:=by
    intro w hw height sw
    have upper:dist w o≤C*d:=calc
      dist w o≤dist w y+dist y o:=dist_triangle _ _ _
      _≤12*r+d:=add_le_add (mem_closedBall.mp hw) dy.le
      _=C*d:=rad
    exact (no _ sw height).not_ge upper
  have bd:=estimate n c flat y yc r rp room avoid
  have caught:=finer (blow o so (ball o (d/2)) (ball_mem_nhds _ (half_pos dp)) (1/r))
  obtain ⟨i,b,⟨q,near,high⟩⟩:=(bd.and caught).exists
  have close:dist (a i • coordinateToEuclidean (s.position q)) y<ε*r/4:=by
    have t:=dist_triangle (a i • coordinateToEuclidean (s.position q)) o y
    rw [dist_comm o y,dy] at t
    rw [threshold]
    linarith only [t,mem_ball.mp near,dp]
  exact high.not_ge (b q close)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_nearby_full_flat_level_of_an_arbitrary_original_blowdown_has_a_genuine_singularity_at_a_controlled_distance_from_the_original_one
