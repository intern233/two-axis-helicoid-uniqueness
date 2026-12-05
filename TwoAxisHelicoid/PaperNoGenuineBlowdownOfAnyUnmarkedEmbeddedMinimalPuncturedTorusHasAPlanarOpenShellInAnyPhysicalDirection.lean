import TwoAxisHelicoid.PaperAnActualOriginalFilledEndCannotCarryShrinkingEssentialShortChordCirclesFlatteningTowardEitherSignOfAnyFixedPlane
import TwoAxisHelicoid.PaperOneLocallyPlanarPhysicalShellOfASingleUnmarkedBlowdownForcesTheOriginalPrescribedConformalFilling
import TwoAxisHelicoid.PaperGeometricInducedAtlas
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Complex Function
open scoped Topology Manifold ContDiff RealInnerProductSpace

/-- No genuine blowdown of any raw embedded minimal punctured torus can
be supported on a central plane throughout one physical annulus. Filling,
normal choice, embedded enclosing loops, and the fixed signed limiting pole
are all constructed on the original surface. -/
theorem no_true_blowdown_of_any_original_unmarked_surface_can_be_planar_on_one_whole_open_physical_shell
    (s:PaperSurface) 
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    (shrinks:Tendsto a atTop (𝓝 0)) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular:∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ x∈L,∀ V∈𝓝 x,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ x∉L,∃ V∈𝓝 x,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    (n:E3)(un:‖n‖=1):¬(∀x∈L,1/3<‖x‖→‖x‖<3→inner ℝ x n=0):=by
  intro flat
  have raw:IsEmbeddedMinimalPuncturedTorus s.image:=⟨s,rfl⟩
  obtain ⟨N,normal⟩:=raw_punctured_torus_has_geometric_unit_normal raw
  obtain ⟨T,hT⟩:=geometric_unit_normal_has_induced_atlas raw normal
  let _:=T
  have fill:=paper_construction_2_9_part_2_of_one_central_planar_shell_of_a_single_genuine_unmarked_blowdown
    s finer shrinks A blowup regular hits outside rfl normal hT un flat
  obtain ⟨E,he⟩:=a_holomorphic_one_point_filling_of_an_original_induced_structure_yields_an_actual_holomorphic_punctured_disk_coordinate raw hT fill
  have emb:=surfaceCartesianEquiv.symm.toHomeomorph.isEmbedding.comp s.closedEmbedding.isEmbedding
  let j:s.carrier≃ₜs.image:=emb.toHomeomorph
  have pos(q:s.carrier):(j q:E3)=coordinateToEuclidean (s.position q):=rfl
  obtain ⟨m,sgn,f,incr,loops⟩:=one_planar_original_blowdown_shell_has_a_single_fixed_signed_pole_and_a_sequence_of_shrinking_enclosing_material_circles
    s normal j E finer shrinks A blowup regular hits outside un flat
  exact an_actual_original_filled_end_cannot_have_a_sequence_of_enclosing_projected_short_arc_circles_flattening_to_either_sign_of_any_plane
    s normal hT E he j pos (fun k=>a (f k)) (fun k=>A.positive (f k)) (shrinks.comp incr.tendsto_atTop) un sgn loops
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.no_true_blowdown_of_any_original_unmarked_surface_can_be_planar_on_one_whole_open_physical_shell
