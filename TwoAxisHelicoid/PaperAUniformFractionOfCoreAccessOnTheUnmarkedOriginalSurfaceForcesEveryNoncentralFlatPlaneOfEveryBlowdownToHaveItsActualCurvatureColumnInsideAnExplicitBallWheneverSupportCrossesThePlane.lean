import TwoAxisHelicoid.PaperAFiniteRegularDiskOfAnAffinePlaneInAnyUnmarkedRawEndBlowdownObstructsCrossingsByTheActualFixedCoreComponentInTheSameObservationBall
import TwoAxisHelicoid.PaperOnEveryUnmarkedOriginalSurfaceAllGenuineFlatHeightsOfEveryActualBlowdownAreExactlyItsSingularHeightsWithAUniqueTrueCurvatureSingularityOnEveryNoncentralPlane
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace

/-- The same capture factor works on all original sequences, at every
spatial radius, for the specified topology-carrying base point. -/
theorem one_uniform_capture_factor_of_the_original_surface_joins_all_material_in_every_rescaled_ball_to_its_fixed_core
    (s:PaperSurface) (core:s.carrier):
    let X:=coordinateToEuclidean ∘ s.position
    ∃ C>0,∀{a:ℕ→ℝ} (D:RawEndLimit s a) (K:ℝ),0<K →
      ∀ᶠ i in (D.l:Filter ℕ),∀q:s.carrier,‖a i • X q‖<K →
        q∈connectedComponentIn ((fun z=>a i • X z) ⁻¹' ball 0 (C*K)) core := by
  intro X
  obtain ⟨ε,ep,B,bp,cover⟩ := (on_every_unmarked_original_embedded_minimal_punctured_torus_all_first_mergers_are_impossible_and_every_fixed_core_captures_a_uniform_fraction_of_every_large_material_ball s core).2.1
  refine ⟨ε⁻¹,inv_pos.mpr ep,?_⟩
  intro a D K kp
  let T:=K/ε
  have tp:0<T:=div_pos kp ep
  have same : ε⁻¹*K=T := by dsimp [T]; ring
  rw [same]
  have shrinks := D.shrinks.mono_left D.finer
  have pos := D.atlas.positive
  filter_upwards [shrinks.eventually_lt_const (div_pos tp bp)] with i hi q hq
  have ai := pos i
  have radius : B ≤ T / a i := ((le_div_iff₀ ai).2 (by
    simpa [mul_comm] using ((lt_div_iff₀ bp).1 hi).le))
  rw [norm_smul,Real.norm_of_nonneg ai.le] at hq
  have bound : ‖X q‖ < ε * (T / a i) := by
    rw [← mul_div_assoc,lt_div_iff₀ ai]
    have id : ε * T = K := by dsimp [T];field_simp
    rw [id,mul_comm]
    exact hq
  have domains : (fun z => a i • X z) ⁻¹' ball 0 T = X ⁻¹' ball 0 (T / a i) := by
    ext z
    simp only [mem_preimage,mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg ai.le]
    rw [lt_div_iff₀ ai,mul_comm]
  rw [domains]
  exact cover _ radius q bound


/-- Any positive genuine flat plane crossed by the support has a curvature
singularity within the horizontal disk of radius at most a fixed multiple
of the size of an actual point above it. The multiple depends only on the
original surface and its fixed core. -/
theorem on_every_actual_positive_flat_plane_the_unique_curvature_column_is_spatially_located_by_every_original_support_point_above_the_plane
    (s:PaperSurface) (core:s.carrier):
    ∃C>0,∀ {a:ℕ→ℝ} (D:RawEndLimit s a) {m:E3} {c:ℝ} (face:IsFlatBlowdownPlane D.atlas m c),
      0<c → ∀x∈D.L,c < inner ℝ x m → ∀K:ℝ,‖x‖<K →
      ∃z:ℂ,‖z‖≤C*K ∧ c • m+concentrationPlaneInclusion face.1 z∈D.P := by
  obtain ⟨C,cp,capture⟩ := one_uniform_capture_factor_of_the_original_surface_joins_all_material_in_every_rescaled_ball_to_its_fixed_core s core
  refine ⟨C,cp,?_⟩
  intro a D m c face pos x xs exceeds K room
  have kp:0<K := (norm_nonneg _).trans_lt room
  by_contra! clean
  let δ:ℝ := (inner ℝ x m-c)/2
  have dp:0<δ := half_pos (sub_pos.mpr exceeds)
  have barrier := D.a_regular_finite_disk_in_a_true_flat_plane_prevents_the_original_core_component_of_its_ball_from_crossing_that_height core face pos (mul_pos cp kp) clean dp
  have op:IsOpen {y:E3 | c+δ < inner ℝ y m} := isOpen_lt continuous_const (continuous_id.inner continuous_const)
  have nx: ball (0:E3) K ∩ {y:E3 | c+δ < inner ℝ y m} ∈ 𝓝 x :=
    inter_mem (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr room)) (op.mem_nhds (show c+δ < inner ℝ x m by dsimp [δ]; linarith))
  obtain ⟨i,⟨p,inside,high⟩,get,low⟩ := (((D.hits x xs _ nx).filter_mono D.finer).and ((capture D K kp).and barrier)).exists
  exact high.not_gt (low p (get p (mem_ball_zero_iff.mp inside)))

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.one_uniform_capture_factor_of_the_original_surface_joins_all_material_in_every_rescaled_ball_to_its_fixed_core
#print axioms TwoAxisHelicoid.Paper.on_every_actual_positive_flat_plane_the_unique_curvature_column_is_spatially_located_by_every_original_support_point_above_the_plane
