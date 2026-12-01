import TwoAxisHelicoid.PaperOriginalGraphEndClauses

/-! Literal Lemma 3.6(4), for the original graph on an arbitrary subset
homeomorphic to a punctured torus. No global minimality or properness is assumed. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Metric Topology Bornology
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 2000000

theorem original_graph_distance_to_helicoid {M K : Set E3} {W : Set (ℝ × ℝ)}
    {u : ℝ × ℝ → ℝ} {p : ℝ} (tails : HasConnectedCompactTails M) (hp : p≠0)
    (h : OriginalGraphWitness M p K W u) : DistTendsToZero M (helicoidSurface p) := by
  obtain ⟨hK,hKM,_,hWc,_,⟨e,he⟩,hdec⟩ := h
  intro ε hε
  obtain ⟨A,hA⟩ := graph_decay_radius hdec ε hε
  obtain ⟨C,hC,_,hKC,hCb⟩ := original_graph_bounded_parameter_image_compact tails hp hK hKM hWc e he hdec A
  obtain ⟨B,hB⟩ := hC.isBounded.subset_closedBall (0:E3)
  refine ⟨B+1,fun x hx hBx => ?_⟩
  have hxC : x∉C := by
    intro h
    have hh := hB h
    rw [mem_closedBall,dist_zero_right] at hh
    linarith
  have hxK : x∉K := fun h => hxC (hKC h)
  let b : W := e.symm ⟨x,hx,hxK⟩
  have hex : x=helicoidMap p b+u b • helicoidNormal p b := by
    simpa only [b,e.apply_symm_apply] using he b
  have hb : A<‖(b:ℝ × ℝ)‖ := by
    by_contra hn
    apply hxC
    rw [hex]
    exact hCb b b.property (le_of_not_gt hn)
  rw [hex]
  calc
    infDist (helicoidMap p b+u b • helicoidNormal p b) (helicoidSurface p)
      ≤ dist (helicoidMap p b+u b • helicoidNormal p b) (helicoidMap p b) :=
        infDist_le_dist_of_mem ⟨b,rfl⟩
    _ = |u b| := by rw [dist_eq_norm,add_sub_cancel_left,norm_smul,norm_helicoidNormal p hp,mul_one,Real.norm_eq_abs]
    _ < ε := hA b b.property hb

theorem original_graph_helicoid_distance_to_surface {M K : Set E3} {W : Set (ℝ × ℝ)}
    {u : ℝ × ℝ → ℝ} {p : ℝ} (hp : p≠0)
    (h : OriginalGraphWitness M p K W u) :
    ∀ ε : ℝ,0<ε → ∃ R : ℝ,∀ b : ℝ × ℝ,R<paperParameterNorm b →
      infDist (helicoidMap p b) M<ε := by
  obtain ⟨_,_,_,hWc,_,⟨e,he⟩,hdec⟩ := h
  obtain ⟨R0,_,inside⟩ := paperRoundExterior_eventually_inside hWc
  intro ε hε
  obtain ⟨A,hA⟩ := graph_decay_radius hdec ε hε
  refine ⟨max R0 (2*A),fun b hb => ?_⟩
  have hbW : b∈W := inside (max R0 (2*A)) (le_max_left _ _) hb
  have hAb : A<‖b‖ := by linarith [(paperParameterNorm_bounds b).2,le_max_right R0 (2*A)]
  calc
    infDist (helicoidMap p b) M ≤ dist (helicoidMap p b) (e ⟨b,hbW⟩) :=
      infDist_le_dist_of_mem (e ⟨b,hbW⟩).property.1
    _ = |u b| := by rw [dist_comm,he,dist_eq_norm,add_sub_cancel_left,norm_smul,norm_helicoidNormal p hp,mul_one,Real.norm_eq_abs]
    _ < ε := hA b hbW hAb

theorem paper_graph_end_distance_part_4 {M K : Set E3} {W : Set (ℝ × ℝ)}
    {u : ℝ × ℝ → ℝ} {p : ℝ} (L : PeriodPair)
    (top : M ≃ₜ PuncturedPeriodTorus L) (hp : p≠0)
    (h : OriginalGraphWitness M p K W u) :
    DistTendsToZero M (helicoidSurface p) ∧
    ∀ ε : ℝ,0<ε → ∃ R : ℝ,∀ b : ℝ × ℝ,R<paperParameterNorm b →
      infDist (helicoidMap p b) M<ε :=
  ⟨original_graph_distance_to_helicoid
    (homeomorphic_punctured_surface_connected_tails (0:PeriodTorus L) top) hp h,
   original_graph_helicoid_distance_to_surface hp h⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_graph_end_distance_part_4
