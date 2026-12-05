import TwoAxisHelicoid.PaperMarkedSpatialConcentrationGivesAJointIdealLimit
import TwoAxisHelicoid.PaperEveryIdealAngleSeesGivenFlatCentralPlane
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal
/-- Every material ideal angle has every unit direction of the given actual
central plane in the first projection of its joint physical/Gauss fiber. -/
theorem every_ideal_angle_carries_the_entire_unit_equator_in_its_joint_Gauss_fiber
    (s:PaperSurface) {M:Set E3} (hs:s.image=M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (j:s.carrier≃ₜM) (jp:∀q,(j q).val=coordinateToEuclidean (s.position q))
    (d:OpenPartialHomeomorph M ℂ) {r R:ℝ} (rp:0<r) (rr:r<R)
    (atlas:letI:=S;d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)
    (target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R})
    (cofinal:∀K:Set M,IsCompact K→∃t>r,∀z:ℂ,r<‖z‖→‖z‖<t→d.symm z∉K)
    (core:IsCompact d.sourceᶜ) (atR:Tendsto (fun p:M=>‖d p‖) (cocompact M) (𝓝 r))
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) (shr:Tendsto a atTop (𝓝 0))
    {P L:Set E3} (A:BlowdownRegularAtlas s a l P L) (origin:(0:E3)∈P)
    (blowup:∀x∈P,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (regular:∀x∉P,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V→
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V) {m:E3}(flat:IsFlatBlowdownPlane A m 0):
    ∀w:RoundEndIdealCircle r,∀x:E3,‖x‖=1 → inner ℝ x m=0 → ∃b:E3,(x,b)∈idealJointSpatialGaussCluster d w N:=by
  intro w x unit eq
  apply spatial_concentration_in_all_windows_gives_joint_cluster_over_that_direction s normal j jp d rr target w cofinal A.positive (l:=(l:Filter ℕ)) unit
  exact every_ideal_window_has_area_at_every_given_central_plane_point s hs normal hS j jp d rp rr atlas target cofinal core atR
    finer shr A origin blowup regular hits outside flat eq w
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_ideal_angle_carries_the_entire_unit_equator_in_its_joint_Gauss_fiber
