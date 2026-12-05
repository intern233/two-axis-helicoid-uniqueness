import TwoAxisHelicoid.PaperPrescribedCollarLabelsOnTrueFlatLeaves
import TwoAxisHelicoid.PaperSeparatedEndWindowsExcludeRawCurvatureSingularity
import TwoAxisHelicoid.PaperOffAxisSingularOriginalSide
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric Topology Function
open scoped Topology Manifold ContDiff ENNReal
/-- The concentration at every ideal angle holds on any given full central
flat blowdown plane of the same marked original finite-modulus end. -/
theorem every_ideal_window_has_area_at_every_given_central_plane_point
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
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V) {m:E3}(flat:IsFlatBlowdownPlane A m 0) {x:E3}(hx:inner ℝ x m=0) :
    ∀u:RoundEndIdealCircle r,∀V∈𝓝 (u:ℂ),x∈areaConcentrationSet
      (s.rescaledAreaFrom {q|j q∈d.source ∧ d (j q)∈V} a) (l:Filter ℕ):=by
  obtain ⟨n,_,fp,each⟩:=prescribed_end_collar_angles_have_true_flat_blowdown_planes s hs normal hS j jp d
    rp rr atlas target cofinal core atR finer shr A origin blowup regular hits outside
  have ort:inner ℝ n x=0:=by
    rw [real_inner_comm]
    rcases flat_blowdown_planes_parallel paper_unconditional_one_sided_disk_estimate s a shr finer A blowup regular
       hits outside fp flat with e|e
    · simpa only [e] using hx
    · rw [e,inner_neg_right,hx,neg_zero]
  intro u
  obtain ⟨J,_,inside,eq,_⟩:=each u u.property
  rw [Set.ext_iff] at eq
  exact (eq x).mpr (show inner ℝ n x∈J from ort ▸ inside)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_ideal_window_has_area_at_every_given_central_plane_point
