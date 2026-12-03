import TwoAxisHelicoid.PaperCompactSurfaceSingleSheetNeighborhoods
import TwoAxisHelicoid.PaperRawCompactLiftsEscapeCore
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology InnerProductSpace
open scoped Topology Manifold ContDiff RealInnerProductSpace
noncomputable section

/-- A compact frontier missing a spatial-limit slice at one height is
eventually free of EVERY approximating surface in a fixed height band. -/
theorem raw_compact_frontier_without_level_has_uniform_original_gap {ι M:Type*} {l:Filter ι}
    (Y:ι→M→E3) {L T:Set E3} (closedL:IsClosed L) (compact:IsCompact T)
    (outside:∀ x∉L,∃ V∈𝓝 x,∀ᶠ j in l,∀ p:M,Y j p∉V)
    (H:E3→ℝ) (cont:Continuous H) {h:ℝ} (disjoint:∀ x∈T,x∈L → H x≠h) :
    ∃ ε:ℝ,0<ε ∧ ∀ᶠ j in l,∀ p:M,Y j p∈T → ε<dist (H (Y j p)) h := by
  have compactH:IsCompact (H '' (T∩L)):=(compact.inter_right closedL).image cont
  have absent:h∉H '' (T∩L):=by rintro ⟨x,⟨xt,xl⟩,eq⟩;exact disjoint x xt xl eq
  obtain ⟨r,rp,ball⟩:=Metric.mem_nhds_iff.mp (compactH.isClosed.isOpen_compl.mem_nhds absent)
  let ε:=r/2
  have ep:0<ε:=half_pos rp
  let K:=T∩H ⁻¹' closedBall h ε
  have ck:IsCompact K:=compact.inter_right (isClosed_closedBall.preimage cont)
  have miss:∀ z∈K,z∉L:=by
    intro z hz zl
    have inside:H z∈Metric.ball h r:=closedBall_subset_ball (by change r/2<r;linarith) hz.2
    exact ball inside ⟨z,⟨hz.1,zl⟩,rfl⟩
  obtain ⟨_,_,sub,tail⟩:=compact_eventual_physical_neighborhood ck (fun j z=>∀ p:M,Y j p≠z) (by
    intro z zk
    obtain ⟨V,vz,ev⟩:=outside z (miss z zk)
    obtain ⟨s,sp,ball⟩:=Metric.mem_nhds_iff.mp vz
    refine ⟨s,sp,ev.mono ?_⟩
    intro j hj y hy p eq
    exact hj p (eq ▸ ball hy))
  refine ⟨ε,ep,tail.mono ?_⟩
  intro j hs p pt
  by_contra! small
  exact hs (Y j p) (sub ⟨pt,mem_closedBall.mpr small⟩) p rfl

/-- A fixed compact spatial region avoiding the blowdown origin eventually
has empty intersection with the rescaled image of any original compact core. -/
theorem raw_compact_region_away_origin_avoids_original_core {s:PaperSurface} {ι:Type*} {l:Filter ι}
    {a:ι→ℝ} (shrinks:Tendsto a l (𝓝 0)) {V:Set E3} (compact:IsCompact V) (away:(0:E3)∉V)
    {C:Set s.carrier} (core:IsCompact C) :
    ∀ᶠ j in l,∀ q:s.carrier,a j • coordinateToEuclidean (s.position q)∈V → q∉C := by
  obtain ⟨r,rp,miss⟩:=Metric.mem_nhds_iff.mp (compact.isClosed.isOpen_compl.mem_nhds away)
  by_cases cn:C.Nonempty
  · let Y:=coordinateToEuclidean ∘ s.position
    have cont:Continuous Y:=coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous
    obtain ⟨q₀,_,high⟩:=core.exists_isMaxOn cn (continuous_norm.comp cont).continuousOn
    have zero:Tendsto (fun j=>‖a j‖*‖Y q₀‖) l (𝓝 0):=by simpa only [norm_zero,zero_mul] using shrinks.norm.mul_const ‖Y q₀‖
    filter_upwards [Metric.tendsto_nhds.mp zero r rp] with j sm
    intro q v qk
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))] at sm
    have h:‖a j • Y q‖<r:=by
      rw [norm_smul];exact (mul_le_mul_of_nonneg_left (show ‖Y q‖≤‖Y q₀‖ from high qk) (norm_nonneg _)).trans_lt sm
    exact miss (mem_ball_zero_iff.mpr h) v
  · exact .of_forall fun _ q _ h=>cn ⟨q,h⟩
end
end TwoAxisHelicoid.Paper
