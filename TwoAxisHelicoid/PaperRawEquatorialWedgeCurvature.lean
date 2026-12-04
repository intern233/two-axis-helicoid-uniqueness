import TwoAxisHelicoid.PaperSingleFlatDiskCurvature

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace

/-- In every isolated-origin blowdown, one flat plane through the
origin gives scale-invariant curvature bounds in a fixed angular
neighborhood of that plane, with a ball radius proportional to the
distance from the origin. -/
theorem raw_isolated_flat_plane_angular_curvature
    (s:PaperSurface) {a:ℕ→ℝ} {l:Ultrafilter ℕ} {S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L) (finer:(l:Filter ℕ)≤atTop) (shrinks:Tendsto a atTop (𝓝 0))
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ j in atTop,∀p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ j in atTop,∃p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ j in atTop,∀p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    (iso:S⊆{0}):
    ∃δ:ℝ,0<δ ∧ δ≤1 ∧ ∀m:E3,IsFlatBlowdownPlane A m 0 → ∀y:E3,y≠0 →
      |inner ℝ y m|≤δ*‖y‖ →
      ∀ᶠ n in (l:Filter ℕ),∀q:s.carrier,dist (a n • coordinateToEuclidean (s.position q)) y<δ*‖y‖ →
        surfaceCurvatureScale (fun t=>a n • s.position t) q≤32/‖y‖ :=by
  obtain ⟨ε,ep,el,control⟩:=raw_single_flat_disk_controls_all_rescaled_curvatures s A finer shrinks regular hits outside
  let δ:=ε/512
  have dp:0<δ:=by dsimp [δ];positivity
  refine ⟨δ,dp,by dsimp [δ];linarith,?_⟩
  intro m flat y yn angle
  let w:=y-inner ℝ y m • m
  have yp:0<‖y‖:=norm_pos_iff.mpr yn
  have height:inner ℝ w m=0:=by
    dsimp [w]
    rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,flat.1];ring
  have dist0:dist y w=|inner ℝ y m|:=by
    rw [dist_eq_norm,show y-w=inner ℝ y m • m by dsimp [w];abel,norm_smul,flat.1,mul_one,Real.norm_eq_abs]
  have dist1:‖y‖-‖w‖≤|inner ℝ y m|:=(norm_sub_norm_le y w).trans_eq ((dist_eq_norm y w).symm.trans dist0)
  have es:ε*‖y‖≤‖y‖:=by simpa only [one_mul] using mul_le_mul_of_nonneg_right el yp.le
  have large:12*(‖y‖/32)<‖w‖:=by dsimp [δ] at angle;nlinarith
  have cut:=control m 0 flat w height (‖y‖/32) (by positivity) large (by
    intro b hb _ bad
    have zero:b=0:=iso bad
    rw [zero,mem_closedBall,dist_zero_left] at hb
    linarith)
  filter_upwards [cut] with n hn q hq
  have near:=dist_triangle (a n • coordinateToEuclidean (s.position q)) y w
  rw [dist0] at near
  have near' := near.trans_lt (add_lt_add_of_lt_of_le hq angle)
  have out:=hn q (near'.trans_le (by dsimp only [δ];nlinarith [mul_nonneg ep.le yp.le]))
  simpa only [one_div,inv_div] using out
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_isolated_flat_plane_angular_curvature
