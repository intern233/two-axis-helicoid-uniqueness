import TwoAxisHelicoid.PaperAtARealSingularPointNontrivialProperMaterialAndMarkedAreaFibersCoincide
import TwoAxisHelicoid.PaperPrescribedCollarLabelsOnTrueFlatLeaves
import TwoAxisHelicoid.PaperOneCoordinatePlaneForEveryTwoAxisBlowdown
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex MeasureTheory
open scoped Topology Manifold ContDiff ENNReal RealInnerProductSpace
/-- On the entire parallel plane through a genuine singularity with nontrivial proper
fiber, the angular concentration marks are exactly that one singular material fiber. -/
theorem singular_material_fiber_is_exactly_the_area_label_set_over_its_entire_parallel_plane
    (s:PaperSurface){M:Set E3}(hs:s.image=M)(j:s.carrier≃ₜM)(jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    {N:E3→E3}(normal:IsGeometricUnitNormalField M N){S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S)
    (d:OpenPartialHomeomorph M ℂ)(hd:letI:=S;d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)
    (core:IsCompact d.sourceᶜ){r R:ℝ}(rp:0<r)(rr:r<R)(target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R})
    (rad:Tendsto (fun p:M=>‖d p‖) (cocompact M) (𝓝 r))
    (cofinal:∀K:Set M,IsCompact K→∃t>r,∀z:ℂ,r<‖z‖→‖z‖<t→d.symm z∉K)
    (a:ℕ→ℝ)(ap:∀i,0<a i)(shr:Tendsto a atTop (𝓝 0))
    (l:Ultrafilter ℕ)(fine:(l:Filter ℕ)≤atTop){P L:Set E3}(A:BlowdownRegularAtlas s a l P L)(org:(0:E3)∈P)
    (blow:∀x∈P,∀V∈𝓝 x,∀C:ℝ,∀ᶠ i in atTop,∃q:s.carrier,a i • coordinateToEuclidean (s.position q)∈V ∧ C<surfaceCurvatureScale (fun w=>a i • s.position w) q)
    (reg:∀x∉P,∃V∈𝓝 x,∃C:ℝ,∀ᶠ i in atTop,∀q:s.carrier,a i • coordinateToEuclidean (s.position q)∈V→surfaceCurvatureScale (fun w=>a i • s.position w) q≤C)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃q:s.carrier,a i • coordinateToEuclidean (s.position q)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀q:s.carrier,a i • coordinateToEuclidean (s.position q)∉V)
    (m:E3)(flat:IsFlatBlowdownPlane A m 0){z:E3}(nz:z≠0)(sz:z∈P)(p u v:RoundEndIdealCircle r):
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    let F:=materialLimitFiber l X (d ∘ j) z
    (p:ℂ)∉F → (u:ℂ)∈F → (v:ℂ)∈F → u≠v →
      ∀w:RoundEndIdealCircle r,∀y:E3,inner ℝ m y=inner ℝ m z → ((w:ℂ)∈F ↔
        ∀V∈𝓝 (w:ℂ),y∈areaConcentrationSet (s.rescaledAreaFrom {q:s.carrier|j q∈d.source ∧ d (j q)∈V} a) (l:Filter ℕ)):=by
  intro X F miss fu fv uv w y level
  have central:=actual_nontrivial_proper_singular_material_fiber_eq_angular_area_concentration s hs j jp normal hS d hd core rp rr target rad cofinal
    a ap shr l fine nz (blow z sz) p u v miss fu fv uv w
  obtain ⟨n,_,nf,marks⟩:=prescribed_end_collar_angles_have_true_flat_blowdown_planes s hs normal hS j jp d rp rr hd target cofinal core rad fine shr A org blow reg hits outside
  have par:=flat_blowdown_planes_parallel paper_unconditional_one_sided_disk_estimate s a shr fine A blow reg hits outside nf flat
  have same:inner ℝ n y=inner ℝ n z:=by rcases par with rfl|rfl <;> simp only [inner_neg_left,level]
  let C:Set E3:={x|∀V∈𝓝 (w:ℂ),x∈areaConcentrationSet (s.rescaledAreaFrom {q:s.carrier|j q∈d.source ∧ d (j q)∈V} a) (l:Filter ℕ)}
  obtain ⟨J,_,_,eq,_⟩:=marks w w.property
  have ce:C={y:E3|inner ℝ n y∈J}:=eq
  change (w:ℂ)∈F ↔ y∈C
  apply central.trans
  change z∈C ↔ y∈C
  rw [ce]
  change inner ℝ n z∈J ↔ inner ℝ n y∈J
  rw [same]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.singular_material_fiber_is_exactly_the_area_label_set_over_its_entire_parallel_plane
