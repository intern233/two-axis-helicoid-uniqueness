import TwoAxisHelicoid.PaperAnEntireRegularPositiveFlatPlaneInAnyGenuineBlowdownForcesAllOriginalMaterialCurvatureBeyondItToVanishUniformlyOnCompactCaps
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace
/-- Local curvature decay near every point of the whole far halfspace, for
the same genuine raw extraction and every original sheet above the plane. -/
theorem every_point_strictly_beyond_an_entire_regular_positive_flat_plane_has_an_actual_vanishing_curvature_window
    (s:PaperSurface){a:ℕ→ℝ}{l:Ultrafilter ℕ}(fine:(l:Filter ℕ)≤atTop)(sh:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V→surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (off:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){m:E3}{c:ℝ}(flat:IsFlatBlowdownPlane A m c)
    (core:s.carrier)(cp:0<c)(plane:∀v:E3,inner ℝ v m=c→v∉S)
    {x:E3}(xp:c< inner ℝ x m):
    ∃r>0,∀η>0,∀ᶠ i in (l:Filter ℕ),∀q:s.carrier,dist (a i • coordinateToEuclidean (s.position q)) x<r→
      surfaceCurvatureScale (fun w=>a i • s.position w) q<η:=by
  let r:=(inner ℝ x m-c)/2
  have rp:0<r:=half_pos (sub_pos.mpr xp)
  let T:=‖x‖+r+1
  have tp:0<T:=by dsimp [T];positivity
  refine ⟨r,rp,?_⟩
  intro η ep
  filter_upwards [an_entire_regular_positive_flat_plane_of_any_genuine_raw_blowdown_forces_vanishing_curvature_of_all_material_beyond_the_plane s fine sh A regular hits off normal flat core cp plane T r η tp rp ep] with i bound
  intro q near
  let y:=a i • coordinateToEuclidean (s.position q)
  have dist':‖y-x‖<r:=by simpa only [dist_eq_norm] using near
  have ht:=abs_real_inner_le_norm (y-x) m
  rw [inner_sub_left,flat.1,mul_one] at ht
  have ny:‖y‖<T:=by have h:=norm_sub_norm_le y x;dsimp [T];linarith only [h,dist']
  have hlev:c+r≤ inner ℝ y m:=by
    have h:-(inner ℝ y m-inner ℝ x m)≤‖y-x‖:=(neg_le_abs _).trans ht
    dsimp [r] at *;linarith only [h,dist']
  have h:=bound q ny hlev
  have sc:surfaceCurvatureScale (fun w=>a i • s.position w) q=surfaceCurvatureScale s.position q/a i:=by
    simpa only [sub_zero] using positive_surface_dilation_curvature s.regular_charts s.minimal (A.positive i) 0 q
  rw [sc];exact (div_lt_iff₀ (A.positive i)).mpr h
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_point_strictly_beyond_an_entire_regular_positive_flat_plane_has_an_actual_vanishing_curvature_window
