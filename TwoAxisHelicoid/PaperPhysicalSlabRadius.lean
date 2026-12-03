import TwoAxisHelicoid.PaperHeightLevelDomains
import TwoAxisHelicoid.LogarithmicGraphCoordinates

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Complex Function
open scoped Topology ContDiff

def physicalHorizontalRadius {M : Set E3} (x : M) : ℝ :=
  ‖spatialGraphProjection 0 1 (WithLp.ofLp (x:E3))‖

theorem physicalHorizontalRadius_continuous {M : Set E3} :
    Continuous (physicalHorizontalRadius (M:=M)) := by
  let C := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
  exact ((spatialGraphProjection 0 1).continuous.comp (C.continuous.comp continuous_subtype_val)).norm

/-- Proper embedding makes sufficiently large horizontal radius automatic on
the bounded-height part of the end, before constructing a conformal coordinate. -/
theorem raw_slab_escapes_horizontal_radius {M : Set E3} (hM : IsEmbeddedMinimalPuncturedTorus M)
    (B R : ℝ) : ∀ᶠ x : M in cocompact M, |(x:E3) 2| ≤ B → R < physicalHorizontalRadius x := by
  obtain ⟨s,hs⟩ := hM
  let C := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
  have emb : IsClosedEmbedding (coordinateToEuclidean ∘ s.position) :=
    C.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
  have closedM : IsClosed M := hs ▸ emb.isClosed_range
  let T := max R B
  let box := Icc (fun _ : Fin 3 => -T) (fun _ : Fin 3 => T)
  have compact : IsCompact ((Subtype.val : M → E3) ⁻¹' (C.symm '' box)) :=
    closedM.isClosedEmbedding_subtypeVal.isProperMap.isCompact_preimage (isCompact_Icc.image C.symm.continuous)
  filter_upwards [compact.compl_mem_cocompact] with x hx
  intro h
  by_contra! small
  apply hx
  let v := C (x:E3)
  let w := spatialGraphProjection 0 1 v
  have rr : |v 0| ≤ T := (abs_re_le_norm w).trans (small.trans (le_max_left _ _))
  have ii : |v 1| ≤ T := (abs_im_le_norm w).trans (small.trans (le_max_left _ _))
  have hh : |v 2| ≤ T := h.trans (le_max_right _ _)
  have bound (j : Fin 3) : |v j| ≤ T := by fin_cases j <;> assumption
  exact ⟨v,⟨fun j => (abs_le.mp (bound j)).1,fun j => (abs_le.mp (bound j)).2⟩,C.symm_apply_apply _⟩

theorem log_graph_physical_radius {M : Set E3} {j : ℂ → M} {u : ℂ → ℝ} {z : ℂ}
    (graph : WithLp.ofLp (j z:E3) = logarithmicGraph u z) :
    physicalHorizontalRadius (j z)=Real.exp z.re := by
  unfold physicalHorizontalRadius
  rw [graph]
  change ‖exp z‖ = _
  exact Complex.norm_exp _

/-- A compact core can always be avoided by restricting the exterior
logarithmic radius of an actual physical graph. -/
theorem log_graph_avoids_compact_core {M : Set E3} {K : Set M} (kc : IsCompact K) (A : ℝ) :
    ∃ a : ℝ, A ≤ a ∧ ∀ (j : ℂ → M) (u : ℂ → ℝ) (z : ℂ), a < z.re →
      WithLp.ofLp (j z:E3) = logarithmicGraph u z → j z ∉ K := by
  obtain ⟨B,hB⟩ := (kc.image physicalHorizontalRadius_continuous).bddAbove
  refine ⟨max A B,le_max_left _ _,?_⟩
  intro j u z hz graph mem
  have upper := hB (show physicalHorizontalRadius (j z) ∈ physicalHorizontalRadius '' K from ⟨j z,mem,rfl⟩)
  rw [log_graph_physical_radius graph] at upper
  linarith [le_max_right A B, Real.add_one_le_exp z.re]

end TwoAxisHelicoid.Paper
