import TwoAxisHelicoid.PaperGenuineLocalRegularLevelArc
import TwoAxisHelicoid.PaperPhysicalNormalLevelRegularity
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Matrix
open scoped Topology ContDiff

/-- A transverse plane physically cuts a filled chart in a two-sided arc
of genuine nonzero ambient velocity at the prescribed point. -/
theorem true_spatial_transverse_chart_has_level_arc {M : Type} [TopologicalSpace M]
    (X : M → RawSpatialCoordinates) (P : ℂ → M) (Y : ℂ → RawSpatialCoordinates)
    {U : Set ℂ} (op : IsOpen U) {c : ℂ} (cu : c ∈ U) (cP : ContinuousOn P U)
    (same : ∀ z∈U, X (P z) = Y z)
    (an : AnalyticAt ℝ Y c) (cf : ConformalCoordinateDerivatives Y c) (inj : Injective (fderiv ℝ Y c))
    (N : E3) (unit : ‖N‖=1) (orth : ∀ w : ℂ, inner ℝ (coordinateToEuclidean (fderiv ℝ Y c w)) N = 0)
    (m : RawSpatialCoordinates) (non : surfaceCartesianEquiv N ⨯₃ m ≠ 0) :
    ∃ (γ : ℝ → M) (τ : RawSpatialCoordinates) (δ : ℝ), γ 0 = P c ∧ 0 < δ ∧ ContinuousOn γ (ball 0 δ) ∧
      (∀ t∈ball 0 δ, m ⬝ᵥ X (γ t) = m ⬝ᵥ X (P c)) ∧ HasDerivAt (X ∘ γ) τ 0 ∧ τ ≠ 0 ∧
      surfaceCartesianEquiv N ⬝ᵥ τ = 0 := by
  let H := physicalHeightCovector m
  have sm := H.contDiff.contDiffAt.comp c (an.contDiffAt (n := ∞))
  obtain ⟨b,bc,db,reg,d,dp,cB,level⟩ := regular_real_height_has_actual_level_arc sm
    (true_spatial_nontangent_level_is_regular an cf inj unit orth m non)
  have onU : b ⁻¹' U ∈ 𝓝 0 := db.continuousAt.preimage_mem_nhds (bc.symm ▸ op.mem_nhds cu)
  obtain ⟨δ,δp,good⟩ := Metric.mem_nhds_iff.mp (inter_mem onU (ball_mem_nhds 0 dp))
  let γ := P ∘ b
  let τ := fderiv ℝ Y c (deriv b 0)
  have smatch : X ∘ γ =ᶠ[𝓝 0] Y ∘ b := eventually_of_mem onU fun t ht => same _ ht
  have derivY := (bc.symm ▸ an.differentiableAt.hasFDerivAt).comp_hasDerivAt 0 db.hasDerivAt
  refine ⟨γ,τ,δ,congrArg P bc,δp,cP.comp (cB.mono (fun _ h => (good h).2)) (fun _ h => (good h).1),?_,?_,?_,?_⟩
  · intro t ht
    rw [show γ t = P (b t) from rfl,same _ (good ht).1,same c cu]
    exact ((physicalHeightCovector_apply _ _).symm.trans (level t (good ht).2)).trans (physicalHeightCovector_apply _ _)
  · simpa only [bc,τ] using derivY.congr_of_eventuallyEq smatch
  · exact fun z => reg (inj (z.trans (map_zero _).symm))
  · rw [dotProduct_comm,←disk_cartesian_inner]
    exact orth _
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.true_spatial_transverse_chart_has_level_arc
