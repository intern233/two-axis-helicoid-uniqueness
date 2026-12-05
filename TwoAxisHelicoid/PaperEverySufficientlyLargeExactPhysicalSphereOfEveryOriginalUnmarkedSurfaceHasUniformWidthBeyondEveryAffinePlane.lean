import TwoAxisHelicoid.PaperNoGenuineBlowdownOfAnyUnmarkedEmbeddedMinimalPuncturedTorusHasAPlanarOpenShellInAnyPhysicalDirection
import TwoAxisHelicoid.PaperOneUniformLinearWidthWorksBothOnEveryLargeMaterialSphereAndOnEveryExactSphereOfEveryOriginalUpperBlowdownSupport
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology
open scoped Topology RealInnerProductSpace

/-- Uniform three-dimensional affine width is an unconditional property of
every late exact material sphere of an unmarked embedded minimal punctured
torus, and of every exact sphere of all its upper set limits. -/
theorem every_large_exact_original_sphere_and_every_exact_sphere_of_every_upper_blowdown_have_uniform_positive_width_against_all_affine_planes
    (s:PaperSurface):
    ∃d>0,(∃B>0,∀R≥B,∀v:E3,‖v‖=1→∀c:ℝ,∃p:s.carrier,
        ‖coordinateToEuclidean (s.position p)‖=R ∧ d*R< |inner ℝ (coordinateToEuclidean (s.position p)) v-c|) ∧
      ∀{a:ℕ→ℝ}{l:Ultrafilter ℕ},(∀i,0<a i)→Tendsto a (l:Filter ℕ) (𝓝 0)→
      ∀L:Set E3,(∀x∉L,∃V∈𝓝 x,∀ᶠ i in (l:Filter ℕ),∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)→
      ∀r>0,∀v:E3,‖v‖=1→∀c:ℝ,∃x∈L,‖x‖=r ∧ d*r< |inner ℝ x v-c|:=by
  apply excluding_central_planar_shells_forces_one_uniform_width_on_all_large_original_spheres_and_all_exact_spheres_in_all_upper_blowdowns
  rintro ⟨a,l,S,L,finer,sh,⟨A⟩,blow,reg,hits,outside,n,un,plane⟩
  exact no_true_blowdown_of_any_original_unmarked_surface_can_be_planar_on_one_whole_open_physical_shell s finer sh A blow reg hits outside n un plane
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_large_exact_original_sphere_and_every_exact_sphere_of_every_upper_blowdown_have_uniform_positive_width_against_all_affine_planes
