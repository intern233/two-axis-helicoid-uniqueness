import TwoAxisHelicoid.PaperOnACommonFilterConvergingRatiosOfGenuineOriginalDilationsTransportEveryPhysicalMaterialWitnessAndEveryTrueCurvatureConcentrationWithTheExactChangeOfSpatialScale
import TwoAxisHelicoid.PaperAllOriginalTwoAxisBlowdownsHaveTheSameCentralCoordinatePlaneWithoutAnyEndHypotheses
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace

/-- A converging positive scale ratio carries every entire witnessed flat
plane to the actual plane with the same normal and the dilated height.
All position and normal samples come from the same material indices. -/
theorem any_true_flat_plane_transfers_with_its_same_unoriented_normal_and_precisely_rescaled_affine_height_between_comparable_original_scales
    {s:PaperSurface} {a b:ℕ→ℝ} {l:Ultrafilter ℕ} (fine:(l:Filter ℕ)≤atTop)
    {S L S' L':Set E3} (A:BlowdownRegularAtlas s a l S L) (B:BlowdownRegularAtlas s b l S' L')
    (dim:dimH S≤1) (dim':dimH S'≤1)
    (reg:∀x∉S,∃V∈𝓝 x,∃C:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V→surfaceCurvatureScale (fun q=>a i • s.position q) p≤C)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (off:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    (reg':∀x∉S',∃V∈𝓝 x,∃C:ℝ,∀ᶠ i in atTop,∀p:s.carrier,b i • coordinateToEuclidean (s.position p)∈V→surfaceCurvatureScale (fun q=>b i • s.position q) p≤C)
    (hits':∀x∈L',∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,b i • coordinateToEuclidean (s.position p)∈V)
    (off':∀x∉L',∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,b i • coordinateToEuclidean (s.position p)∉V)
    {k:ℝ} (kp:0<k) (ratio:Tendsto (fun i=> b i/a i) (l:Filter ℕ) (𝓝 k))
    {m:E3} {c:ℝ} (face:IsFlatBlowdownPlane A m c) :
    IsFlatBlowdownPlane B m (k*c) := by
  obtain ⟨N,normal⟩ := raw_punctured_torus_has_geometric_unit_normal (show IsEmbeddedMinimalPuncturedTorus s.image from ⟨s,rfl⟩)
  let X := coordinateToEuclidean ∘ s.position
  obtain ⟨_,un,orth⟩ := original_geometric_normal_in_physical_chart s rfl normal
  obtain ⟨y,yh,free⟩ := physical_affine_plane_has_point_off_one_dimensional_set dim' face.1 (k*c)
  apply B.flat_plane_of_original_normal_approximations fine reg' hits' off' (N ∘ X) un orth face.1 ⟨y,free,(real_inner_comm _ _).trans yh⟩
  intro x level ρ ε rp ep
  let u := k⁻¹ • x
  have up : inner ℝ u m=c := by dsimp [u]; rw [real_inner_smul_left,level,←mul_assoc,inv_mul_cancel₀ kp.ne',one_mul]
  have xpos : k • u=x := by dsimp [u]; rw [smul_smul,mul_inv_cancel₀ kp.ne',one_smul]
  let pred := fun (_:ℕ) (p:s.carrier) => ‖(N ∘ X) p-m‖<ε ∨ ‖(N ∘ X) p+m‖<ε
  have marks (V:Set E3) (nv:V∈𝓝 u) : ∀ᶠ i in (l:Filter ℕ),∃p:s.carrier,a i • X p∈V ∧ pred i p := by
    obtain ⟨r,rr,sub⟩ := Metric.mem_nhds_iff.mp nv
    apply (A.flat_plane_realized_by_original_normals_at_every_point fine reg hits off (N ∘ X) un orth face dim up rr ep).mono
    rintro i ⟨p,close,orient⟩
    exact ⟨p,sub (mem_ball.mpr close),orient⟩
  have near : ball x ρ ∈ 𝓝 (k • u) := xpos.symm ▸ ball_mem_nhds x rp
  exact converging_ratios_of_physical_scales_transport_all_material_tests_on_the_same_filter A.positive ratio X pred marks (ball x ρ) near

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.any_true_flat_plane_transfers_with_its_same_unoriented_normal_and_precisely_rescaled_affine_height_between_comparable_original_scales
