import TwoAxisHelicoid.PaperGraphPitchNormalization
import TwoAxisHelicoid.OriginalAnnalsTheorem

/-! Proposition4.5: the actual C1 normal graph is over the SAME supplied
weak positional asymptote. The shape bound is proved internally from the
original two-axis embedded surface; there is no curvature input. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Metric Topology
open scoped Topology ContDiff Manifold RealInnerProductSpace
set_option maxHeartbeats 1600000

theorem paper_given_asymptote_has_c1_graph (s : PaperSurface) {H : Set E3} (hH : IsHelicoid H)
    (hd : DistTendsToZero s.image H) (hl : ContainsOrthogonalLines s.image) :
    HasC1GraphEnd s.image H := by
  obtain ⟨Z, U, p, hp, rfl, -⟩ := hH
  obtain ⟨F, hF⟩ := frame_of_isometry U
  let s' := s.transport F
  have hne : (U '' helicoidSurface p).Nonempty := (Set.range_nonempty (helicoidMap p)).image U
  have h1 := (approaches_of_dist s hne hd).affine_image F.linear.toContinuousLinearMap F.offset
  have himg : (fun x => F.offset + F.linear.toContinuousLinearMap x) '' range s.position =
      range s'.position := by
    rw [← range_comp]; rfl
  have hhel : (fun x => F.offset + F.linear.toContinuousLinearMap x) ''
      (coordinateToEuclidean ⁻¹' (U '' helicoidSurface p)) = range (axisRuledHelicoid I p⁻¹ 0) := by
    rw [← helicoid_preimage p hp]
    ext v
    constructor
    · rintro ⟨w, ⟨y, hy, hyw⟩, rfl⟩
      change coordinateToEuclidean (F.homeo w) ∈ helicoidSurface p
      rw [hF, ← hyw, U.symm_apply_apply]
      exact hy
    · intro hv
      refine ⟨F.homeo.symm v, ?_, F.homeo.apply_symm_apply v⟩
      have e := hF (F.homeo.symm v)
      rw [F.homeo.apply_symm_apply] at e
      refine ⟨coordinateToEuclidean v, hv, ?_⟩
      rw [e, U.apply_symm_apply]
  rw [himg, hhel] at h1
  obtain ⟨ℓ₁, ℓ₂, v₁, v₂, hl₁, hl₂, horth, hs₁, hs₂⟩ := hl
  obtain ⟨A₁, l₁⟩ := line_coords s hl₁ hs₁
  obtain ⟨A₂, l₂⟩ := line_coords s hl₂ hs₂
  have tl (A V : Fin 3 → ℝ) (l : ∀ t : ℝ, A + t • V ∈ range s.position) :
      ∀ t : ℝ, (F.offset + F.linear A) + t • F.linear V ∈ range s'.position := by
    intro t
    obtain ⟨q, hq⟩ := l t
    refine ⟨q, ?_⟩
    change F.offset + F.linear (s.position q) = _
    rw [hq, map_add, map_smul, add_assoc]
  have hz (v : E3) (hv : v ≠ 0) : F.linear (WithLp.ofLp v) ≠ 0 := fun h =>
    ofLp_ne_zero hv (F.linear.injective (h.trans (map_zero _).symm))
  have horth' : F.linear (WithLp.ofLp v₁) ⬝ᵥ F.linear (WithLp.ofLp v₂) = 0 := by
    rw [F.orthogonal, ← inner_eq_dot]; exact horth
  obtain ⟨axes, hpitch⟩ := axes_of_orthogonal_lines s' (inv_ne_zero hp) h1 _ _ _ _
    (hz v₁ hl₁.1) (hz v₂ hl₂.1) horth' (tl _ _ l₁) (tl _ _ l₂)
  have h2 : ApproachesSetAtInfinity (range s'.position) (range (axisRuledHelicoid I axes.pitch 0)) := by
    rw [hpitch]; exact h1
  let σ:=s'.toPositional axes h2
  have tube := positional_c1_graph_of_bounded_shape σ
    (original_positional_bounded_physical_end_curvature σ)
  have graph := graph_end_of_normalized_image σ.position σ.axes.pitch_ne
    (graph_end_over_one_of_tube_graph _
      ((axisSpatialNormalization σ.axes.pitch_ne ![0,0,0]).isClosedEmbedding.comp σ.closedEmbedding) tube)
  change HasC1GraphEnd s'.image (helicoidSurface axes.pitch⁻¹) at graph
  rw [hpitch,inv_inv] at graph
  have himage : s'.image=U.symm '' s.image := by
    change range (coordinateToEuclidean ∘ (F.homeo ∘ s.position)) =
      U.symm '' range (coordinateToEuclidean ∘ s.position)
    rw [← range_comp]
    congr 1
    funext q
    exact hF (s.position q)
  have result:=graphEnd_isometry U graph
  rw [himage,image_image] at result
  simpa only [U.apply_symm_apply,image_id'] using result

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_given_asymptote_has_c1_graph
