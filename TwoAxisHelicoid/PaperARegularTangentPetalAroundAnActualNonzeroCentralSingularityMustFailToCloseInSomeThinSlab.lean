import TwoAxisHelicoid.PaperEveryNonzeroCoplanarSingularityHasAnActualRegularTangentPetalOnOneSignedOriginalAxis
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Filter Metric Topology InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace unitInterval

/-- This circle, its signed half-plane, and the forbidden thickness are
constructed for the same singularity of the original sequence. -/
theorem an_isolated_nonzero_central_blowup_has_a_regular_based_petal_with_no_closed_original_lift_in_one_thin_slab
    (s : PaperSurface) {a : ℕ → ℝ} (ap : ∀ i, 0 < a i) (sh : Tendsto a atTop (𝓝 0))
    {S : Set E3} (count : S.Countable) (o : E3) (oh : o 1 = 0) (nz : o ≠ 0)
    (blow : ∀ V ∈ 𝓝 o, ∀ B : ℝ, ∀ᶠ i in atTop, ∃ q : s.carrier,
      a i • coordinateToEuclidean (s.position q) ∈ V ∧
      B < surfaceCurvatureScale (fun p => a i • s.position p) q) :
    let Q := physicalTwoAxisAmbientProjection
    let X := trueTwoAxisPlanePoint
    let Z := fun i (p : s.carrier) => a i • coordinateToEuclidean (s.position p)
    ∃ (k : Fin 3) (b : ℝ) (γ : C(unitInterval,ℂ)) (d h : ℝ),
      (k = 0 ∨ k = 2) ∧ b ≠ 0 ∧ 0 < d ∧ 0 < h ∧ γ 1 = γ 0 ∧ X (γ 0) k = 0 ∧
      (∀ t, inner ℝ (X (γ t)) e2 = 0 ∧ X (γ t) ∉ S) ∧ (∀ t, d ≤ ‖γ t‖) ∧
      (∀ t ∈ Ioo (0 : unitInterval) 1, 0 < b * (X (γ t)) k) ∧
      ∀ᶠ i in atTop, ∀ G : C(unitInterval,s.carrier),
        (∀ t, Q (Z i (G t)) = γ t ∧ |(Z i (G t)) 1| < h) → G 1 ≠ G 0 := by
  intro Q X Z
  obtain ⟨k,b,c,r,γ,e,axis,bn,same,_,small,innerDisk,loop,base,plane,clear,turn,side⟩ :=
    every_nonzero_point_in_a_countable_central_singular_set_admits_a_regular_single_turn_petal_on_an_actual_axis
      count o oh nz
  obtain ⟨h,hp,avoid⟩ := every_single_turn_lift_around_a_true_off_origin_singularity_in_a_sufficiently_thin_slab_has_distinct_material_endpoints
    s ap sh nz blow same innerDisk small
  refine ⟨k,b,γ,‖c‖-r,h,axis,bn,sub_pos.mpr small,hp,loop,base,plane,clear,side,avoid.mono ?_⟩
  intro i hi G track
  exact (hi e G G.continuous (fun t => (track t).1.trans (turn t))
    (fun t => by rw [oh,sub_zero]; exact (track t).2.le)).symm
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.an_isolated_nonzero_central_blowup_has_a_regular_based_petal_with_no_closed_original_lift_in_one_thin_slab
