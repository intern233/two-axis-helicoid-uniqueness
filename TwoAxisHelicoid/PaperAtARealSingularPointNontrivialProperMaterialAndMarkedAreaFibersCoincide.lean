import TwoAxisHelicoid.PaperInteriorSingularMaterialMarksForceActualSpatialAreaConcentration
import TwoAxisHelicoid.PaperEveryNontrivialProperConnectedRoundFiberIsApproachedThroughItsInteriorMarks
import TwoAxisHelicoid.PaperGenuineAngularAreaConcentrationAlwaysHasAnActualMaterialSample
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex MeasureTheory
open scoped Topology Manifold ContDiff ENNReal
/-- At a nonzero true singularity whose material fiber is a nontrivial proper subset of
the marked circle, convergent actual samples and divergent marked geometric area give
exactly the same labels, including both endpoints of its arc. -/
theorem actual_nontrivial_proper_singular_material_fiber_eq_angular_area_concentration
    (s:PaperSurface){M:Set E3}(hs:s.image=M)(j:s.carrier≃ₜM)(jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    {N:E3→E3}(normal:IsGeometricUnitNormalField M N){S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S)
    (d:OpenPartialHomeomorph M ℂ)(hd:letI:=S;d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)
    (core:IsCompact d.sourceᶜ){r R:ℝ}(rp:0<r)(rr:r<R)(target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R})
    (rad:Tendsto (fun p:M=>‖d p‖) (cocompact M) (𝓝 r))
    (cofinal:∀K:Set M,IsCompact K→∃t>r,∀z:ℂ,r<‖z‖→‖z‖<t→d.symm z∉K)
    (a:ℕ→ℝ)(ap:∀i,0<a i)(shr:Tendsto a atTop (𝓝 0))
    (l:Ultrafilter ℕ)(fine:(l:Filter ℕ)≤atTop){z:E3}(nz:z≠0)
    (sing:∀U∈𝓝 z,∀C:ℝ,∀ᶠ i in atTop,∃q:s.carrier,
      a i • coordinateToEuclidean (s.position q)∈U ∧ C<surfaceCurvatureScale (fun w=>a i • s.position w) q)
    (p u v:RoundEndIdealCircle r):
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    let F:=materialLimitFiber l X (d ∘ j) z
    (p:ℂ)∉F → (u:ℂ)∈F → (v:ℂ)∈F → u≠v →
      ∀w:ℂ,w∈F ↔ ∀V∈𝓝 w,z∈areaConcentrationSet (s.rescaledAreaFrom {q:s.carrier|j q∈d.source ∧ d (j q)∈V} a) (l:Filter ℕ):=by
  intro X F miss first second uv w
  obtain ⟨_,conn,bound⟩:=raw_nonzero_singular_point_has_compact_connected_material_ideal_fiber s j jp d core rad a ap shr l fine nz sing
  constructor
  · intro hw V nv
    let w':RoundEndIdealCircle r:=⟨w,mem_sphere_zero_iff_norm.mp (bound hw)⟩
    have oth:∃y:RoundEndIdealCircle r,(y:ℂ)∈F ∧ w'≠y:=by
      by_cases eq:w'=u
      · exact ⟨v,second,eq ▸ uv⟩
      · exact ⟨u,first,eq⟩
    obtain ⟨y,yf,wy⟩:=oth
    obtain ⟨c,vc,ic⟩:=every_mark_of_a_nontrivial_proper_connected_round_fiber_is_approached_from_its_interior rp conn.isPreconnected
      (fun _ h=>mem_sphere_zero_iff_norm.mp (bound h)) p w' y miss hw yf wy nv
    exact interior_points_of_a_proper_singular_ideal_fiber_force_true_angular_area_concentration s hs j jp normal hS d hd core rp rr target rad cofinal
      a ap shr l fine nz sing c p miss ic V vc
  · exact true_joint_angular_area_concentration_gives_an_actual_material_limit s j d a l fine z w
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.actual_nontrivial_proper_singular_material_fiber_eq_angular_area_concentration
