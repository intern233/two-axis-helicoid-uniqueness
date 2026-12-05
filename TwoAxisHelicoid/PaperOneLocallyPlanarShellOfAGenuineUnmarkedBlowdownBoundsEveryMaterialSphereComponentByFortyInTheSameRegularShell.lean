import TwoAxisHelicoid.PaperAnOriginalPlanarBlowdownForcesUniformHorizontalMaterialAndNormalControlThroughoutEveryFixedPuncturedShell
import TwoAxisHelicoid.PaperAnyTwoPointsInOneMaterialUnitSphereComponentInAFlatOriginalShellHaveABoundedLengthPathInTheSameShell
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology RealInnerProductSpace unitInterval ENNReal
/-- A true blowdown which is planar just on one open shell supplies an
absolute length bound, on that same blowdown, between all pairs on each
original material sphere component. The whole shell used by the paths
has genuine local original curvature bounds. -/
theorem one_planar_shell_of_a_genuine_blowdown_gives_bounded_actual_paths_on_every_material_sphere_component
    (s:PaperSurface){a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(sh:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (reg:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V→
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {n:E3}(un:‖n‖=1)(plane:∀x∈L,1/3<‖x‖→‖x‖<3→inner ℝ x n=0):
    let Y:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
    let K:Set E3:={x|1/2≤‖x‖ ∧ ‖x‖≤2}
    (∀x∈K,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,Y i p∈V→surfaceCurvatureScale (fun q=>a i • s.position q) p≤B) ∧
    ∀ᶠ i in (l:Filter ℕ),∀p:s.carrier,‖Y i p‖=1→∀q∈connectedComponentIn {w:s.carrier|‖Y i w‖=1} p,
      ∃γ:C(unitInterval,s.carrier),γ 0=p ∧ γ 1=q ∧ (∀t,Y i (γ t)∈K) ∧ eVariationOn (Y i ∘ γ) univ≤(40:ℝ≥0∞):=by
  intro Y K
  let U:Set E3:={x|1/3<‖x‖ ∧ ‖x‖<3}
  have op:IsOpen U:=(isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have ck:IsCompact K:=(isCompact_closedBall (0:E3) 2).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
    (fun x (h:x∈K)=>mem_closedBall_zero_iff.mpr h.2)
  have sub:K⊆U:=fun _ h=>⟨by linarith [h.1],by linarith [h.2]⟩
  have avoid(x:E3)(h:x∈K):x≠0:=by
    intro eq
    have low:=h.1
    rw [eq,norm_zero] at low
    norm_num at low
  have localPlane(x:E3)(hx:x∈L)(xu:x∈U):inner ℝ x n=0:=plane x hx xu.1 xu.2
  constructor
  · intro x h
    by_cases xl:x∈L
    · obtain ⟨hx,_⟩:=local_affine_planarity_of_actual_support_at_a_nonzero_point_excludes_singularity_and_fixes_its_normal s sh A blow outside xl (avoid x h) un (op.mem_nhds (sub h)) localPlane
      exact reg x hx.2
    · obtain ⟨V,nb,miss⟩:=outside x xl
      exact ⟨V,nb,0,miss.mono (fun i hi p hp=>(hi p hp).elim)⟩
  · obtain ⟨N,normal⟩:=raw_punctured_torus_has_geometric_unit_normal (show IsEmbeddedMinimalPuncturedTorus s.image from ⟨s,rfl⟩)
    have evt:=a_planar_original_blowdown_has_uniform_small_height_and_transverse_original_normals_on_every_compact_punctured_region
      s normal finer sh A blow reg hits outside un op localPlane ck sub avoid (ε:=1/8) (by norm_num)
    filter_upwards [evt] with i hi
    exact each_material_unit_sphere_component_in_one_transverse_flat_shell_has_uniformly_bounded_physical_diameter s normal
      (A.positive i) un (fun p lo near=>hi p ⟨lo,near⟩)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.one_planar_shell_of_a_genuine_blowdown_gives_bounded_actual_paths_on_every_material_sphere_component
