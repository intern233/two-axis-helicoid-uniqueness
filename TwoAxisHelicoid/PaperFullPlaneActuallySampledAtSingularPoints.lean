import TwoAxisHelicoid.PaperRegularPointsDenseInEveryPhysicalPlane
import TwoAxisHelicoid.PaperOpenScaleEventsForPlaneNormalSamples
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace ContDiff Manifold
/-- Every point of a true flat plane, including its singular points,
is sampled by nearby original material with its actual normal tending
to a sign of the flat normal. -/
theorem BlowdownRegularAtlas.flat_plane_realized_by_original_normals_at_every_point
    {s:PaperSurface}{a:ℕ→ℝ}{l:Ultrafilter ℕ}(A:BlowdownRegularAtlas s a l S L)
    (finer:(l:Filter ℕ)≤atTop)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ j in atTop,∀p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ j in atTop,∃p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ j in atTop,∀p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    (N:s.carrier→E3)(unit:∀q,‖N q‖=1)
    (orth:∀ q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    {m x:E3}{c ρ ε:ℝ}(flat:IsFlatBlowdownPlane A m c)(dim:dimH S≤1)(plane:inner ℝ x m=c)(rp:0<ρ)(ep:0<ε):
    ∀ᶠ j in (l:Filter ℕ),∃p:s.carrier,dist (a j • coordinateToEuclidean (s.position p)) x<ρ ∧
      (‖N p-m‖<ε ∨ ‖N p+m‖<ε):=by
  obtain ⟨y,e,near,reg⟩:=physical_planar_ball_has_point_off_one_dimensional_set dim flat.1 x (half_pos rp)
  filter_upwards [A.flat_plane_eventually_realized_with_normals finer regular hits outside N unit orth
    flat reg (e.trans plane) (half_pos rp) ep] with i hi
  obtain ⟨p,hp,hn⟩:=hi
  exact ⟨p,by linarith [dist_triangle (a i • coordinateToEuclidean (s.position p)) y x],hn⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.flat_plane_realized_by_original_normals_at_every_point
