import TwoAxisHelicoid.PaperGraphEuclideanExterior

/-! The original witnesses K,W,u in Lemma 3.6, with literal Euclidean
round exteriors and the same graph map after restriction. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Metric Topology Bornology
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 2200000

def OriginalGraphWitness (M : Set E3) (p : ℝ) (K : Set E3)
    (W : Set (ℝ × ℝ)) (u : ℝ × ℝ → ℝ) : Prop :=
  IsCompact K ∧ K⊆M ∧ IsOpen W ∧ IsCompact Wᶜ ∧ ContDiffOn ℝ 1 u W ∧
    (∃ e : W ≃ₜ (M\K : Set E3),∀ b : W,(e b:E3)=helicoidMap p b+u b • helicoidNormal p b) ∧
    Tendsto (fun b => |u b|+helicoidGradNorm p u b) (cobounded (ℝ × ℝ)⊓𝓟 W) (𝓝 0)

theorem original_graph_round_witnesses {M K : Set E3} {W : Set (ℝ × ℝ)}
    {u : ℝ × ℝ → ℝ} {p : ℝ} (tails : HasConnectedCompactTails M) (hp : p≠0)
    (h : OriginalGraphWitness M p K W u) :
    ∃ R0 : ℝ,0<R0 ∧ ∀ R≥R0,paperRoundExterior R⊆W ∧
      OriginalGraphWitness M p
        (M\((fun b => helicoidMap p b+u b • helicoidNormal p b) '' paperRoundExterior R))
        (paperRoundExterior R) u := by
  obtain ⟨hK,hKM,_,hWc,hC1,⟨e,he⟩,hdec⟩ := h
  obtain ⟨R0,hR0,inside⟩ := paperRoundExterior_eventually_inside hWc
  refine ⟨R0,hR0,fun R hR => ⟨inside R hR,?_,sdiff_subset,
    paperRoundExterior_open R,paperRoundExterior_complement_compact R,
    hC1.mono (inside R hR),?_,?_⟩⟩
  · apply original_graph_open_complement_compact tails hp hK hKM hWc e he hdec
      (paperRoundExterior_open R) (inside R hR) R
    intro b _ hb
    exact (paperParameterNorm_bounds b).1.trans (le_of_not_gt hb)
  · exact original_graph_restriction_homeomorph hKM e he (inside R hR)
  · exact hdec.mono_left (inf_le_inf_left _ (Filter.principal_mono.mpr (inside R hR)))

theorem paperRoundExterior_nonempty (R : ℝ) : (paperRoundExterior R).Nonempty := by
  refine ⟨(|R|+1,0),?_⟩
  have hp : 0 < |R| + 1 := by positivity
  have he : paperParameterNorm (|R|+1,0)=|R|+1 := by
    rw [paperParameterNorm, Complex.equivRealProdCLM_symm_apply]
    simp only [Complex.ofReal_zero,zero_mul,add_zero]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
  change R<paperParameterNorm (|R|+1,0)
  rw [he]
  linarith [le_abs_self R]

theorem original_graph_round_sup_decay {M K : Set E3} {W : Set (ℝ × ℝ)}
    {u : ℝ × ℝ → ℝ} {p : ℝ} (tails : HasConnectedCompactTails M) (hp : p≠0)
    (h : OriginalGraphWitness M p K W u) :
    Tendsto (fun R : ℝ => sSup ((fun b => |u b|) '' paperRoundExterior R)) atTop (𝓝 0) := by
  obtain ⟨hK,hKM,_,hWc,_,⟨e,he⟩,hdec⟩ := h
  obtain ⟨B,hB⟩ := original_graph_displacement_bounded tails hp hK hKM hWc e he hdec
  obtain ⟨R0,_,inside⟩ := paperRoundExterior_eventually_inside hWc
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨A,hA⟩ := graph_decay_radius hdec (ε/2) (by positivity)
  refine ⟨max R0 (2*A+1),fun R hR => ?_⟩
  have hRR : R0≤R := (le_max_left _ _).trans hR
  have hbounded : BddAbove ((fun b => |u b|) '' paperRoundExterior R) := by
    refine ⟨B,?_⟩
    rintro x ⟨b,hb,rfl⟩
    exact hB b (inside R hRR hb)
  have hnonempty : ((fun b => |u b|) '' paperRoundExterior R).Nonempty :=
    (paperRoundExterior_nonempty R).image _
  have hlow : 0 ≤ sSup ((fun b => |u b|) '' paperRoundExterior R) := by
    obtain ⟨b,hb⟩ := paperRoundExterior_nonempty R
    exact (abs_nonneg (u b)).trans (le_csSup hbounded (mem_image_of_mem _ hb))
  have hhigh : sSup ((fun b => |u b|) '' paperRoundExterior R)≤ε/2 := by
    apply csSup_le hnonempty
    rintro x ⟨b,hb,rfl⟩
    have hb' : R<paperParameterNorm b := hb
    have hAb : A<‖b‖ := by
      linarith [(paperParameterNorm_bounds b).2,le_max_right R0 (2*A+1)]
    exact (hA b (inside R hRR hb) hAb).le
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hlow]
  linarith

theorem paperParameterNorm_tendsto_iff {ι : Type*} {l : Filter ι} {b : ι → ℝ × ℝ} :
    Tendsto (fun j => paperParameterNorm (b j)) l atTop ↔
      Tendsto (fun j => ‖b j‖) l atTop := by
  constructor
  · intro h
    apply Filter.tendsto_atTop.2
    intro A
    filter_upwards [(Filter.tendsto_atTop.1 h) (2*A)] with j hj
    linarith [(paperParameterNorm_bounds (b j)).2]
  · intro h
    apply Filter.tendsto_atTop.2
    intro A
    filter_upwards [(Filter.tendsto_atTop.1 h) A] with j hj
    exact hj.trans (paperParameterNorm_bounds (b j)).1

theorem paper_graph_end_exterior_parts_1_2_3
    {M K : Set E3} {W : Set (ℝ × ℝ)} {u : ℝ × ℝ → ℝ} {p : ℝ}
    (L : PeriodPair) (top : M ≃ₜ PuncturedPeriodTorus L) (hp : p≠0)
    (h : OriginalGraphWitness M p K W u) :
    (∃ B : ℝ,∀ b∈W,|u b|≤B) ∧
    (∃ R0 : ℝ,0<R0 ∧ ∀ R≥R0,paperRoundExterior R⊆W ∧
      OriginalGraphWitness M p
        (M\((fun b => helicoidMap p b+u b • helicoidNormal p b) '' paperRoundExterior R))
        (paperRoundExterior R) u) ∧
    Tendsto (fun R : ℝ => sSup ((fun b => |u b|) '' paperRoundExterior R)) atTop (𝓝 0) ∧
    ∀ b : ℕ → ℝ × ℝ,(∀ j,b j∈W) →
      (Tendsto (fun j => ‖helicoidMap p (b j)+u (b j) • helicoidNormal p (b j)‖) atTop atTop ↔
        Tendsto (fun j => paperParameterNorm (b j)) atTop atTop) := by
  have tails := homeomorphic_punctured_surface_connected_tails (0:PeriodTorus L) top
  have hround := original_graph_round_witnesses tails hp h
  have hsup := original_graph_round_sup_decay tails hp h
  obtain ⟨hK,hKM,_,hWc,_,⟨e,he⟩,hdec⟩ := h
  refine ⟨original_graph_displacement_bounded tails hp hK hKM hWc e he hdec,
    hround,hsup,?_⟩
  intro b hb
  exact (original_graph_parameter_escape_iff tails hp hK hKM hWc e he hdec atTop b hb).trans
    paperParameterNorm_tendsto_iff.symm

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.original_graph_round_witnesses
#print axioms TwoAxisHelicoid.Paper.original_graph_round_sup_decay
#print axioms TwoAxisHelicoid.Paper.paper_graph_end_exterior_parts_1_2_3
