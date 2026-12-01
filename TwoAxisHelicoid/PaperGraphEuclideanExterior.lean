import TwoAxisHelicoid.PaperGraphRoundRestrictions

/-! Literal Euclidean parameter radius and W_R of the final manuscript.
The product type ℝ × ℝ carries the maximum norm in Lean; the manuscript's
round Euclidean exterior is explicitly distinguished here. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Metric Topology Bornology
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1800000

def paperParameterNorm (b : ℝ × ℝ) : ℝ := ‖Complex.equivRealProdCLM.symm b‖
def paperRoundExterior (R : ℝ) : Set (ℝ × ℝ) := {b | R<paperParameterNorm b}

theorem paperParameterNorm_sq (b : ℝ × ℝ) :
    paperParameterNorm b^2=b.1^2+b.2^2 := by
  rw [paperParameterNorm,Complex.sq_norm]
  simp [normSq_apply,pow_two]

theorem paperParameterNorm_bounds (b : ℝ × ℝ) :
    ‖b‖≤paperParameterNorm b ∧ paperParameterNorm b≤2*‖b‖ := by
  have hr := Complex.abs_re_le_norm (Complex.equivRealProdCLM.symm b)
  have hi := Complex.abs_im_le_norm (Complex.equivRealProdCLM.symm b)
  have hu := Complex.norm_le_abs_re_add_abs_im (Complex.equivRealProdCLM.symm b)
  simp only [Complex.equivRealProdCLM_symm_apply_re,Complex.equivRealProdCLM_symm_apply_im] at hr hi hu
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  exact ⟨max_le hr hi,hu.trans (by linarith [le_max_left |b.1| |b.2|,le_max_right |b.1| |b.2|])⟩

theorem paperRoundExterior_open (R : ℝ) : IsOpen (paperRoundExterior R) :=
  isOpen_lt continuous_const Complex.equivRealProdCLM.symm.continuous.norm

theorem paperRoundExterior_complement_compact (R : ℝ) :
    IsCompact (paperRoundExterior R)ᶜ := by
  apply (isCompact_closedBall (0:ℝ × ℝ) R).of_isClosed_subset (paperRoundExterior_open R).isClosed_compl
  intro b hb
  rw [mem_closedBall,dist_zero_right]
  exact (paperParameterNorm_bounds b).1.trans (le_of_not_gt hb)

theorem paperRoundExterior_eventually_inside {W : Set (ℝ × ℝ)} (hWc : IsCompact Wᶜ) :
    ∃ R0 : ℝ,0<R0 ∧ ∀ R≥R0,paperRoundExterior R⊆W := by
  obtain ⟨B,hB⟩ := hWc.isBounded.subset_closedBall (0:ℝ × ℝ)
  refine ⟨2*max B 0+1,by positivity,?_⟩
  intro R hR b hb
  by_contra hn
  have hh := hB hn
  rw [mem_closedBall,dist_zero_right] at hh
  have hu := (paperParameterNorm_bounds b).2
  change R<paperParameterNorm b at hb
  linarith [le_max_left B 0]

theorem original_graph_open_complement_compact
    {M K : Set E3} {W T : Set (ℝ × ℝ)} {u : ℝ × ℝ → ℝ} {p : ℝ}
    (tails : HasConnectedCompactTails M) (hp : p≠0)
    (hK : IsCompact K) (hKM : K⊆M) (hWc : IsCompact Wᶜ)
    (e : W ≃ₜ (M\K : Set E3))
    (he : ∀ b : W,(e b : E3)=helicoidMap p b+u b • helicoidNormal p b)
    (hdec : Tendsto (fun b => |u b|+helicoidGradNorm p u b)
      (cobounded (ℝ × ℝ)⊓𝓟 W) (𝓝 0))
    (hT : IsOpen T) (outer : T⊆W) (R : ℝ) (bound : ∀ b∈W,b∉T → ‖b‖≤R) :
    IsCompact (M\((fun b => helicoidMap p b+u b • helicoidNormal p b) '' T)) := by
  let Ξ := fun b => helicoidMap p b+u b • helicoidNormal p b
  let KR := M\(Ξ '' T)
  let U : Set W := (Subtype.val : W → ℝ × ℝ) ⁻¹' T
  have hU : IsOpen U := hT.preimage continuous_subtype_val
  have himg : (Subtype.val : M → E3) ⁻¹' (Ξ '' T)=graphChartToSurface e '' U := by
    ext x
    constructor
    · rintro ⟨b,hb,hbx⟩
      refine ⟨⟨b,outer hb⟩,hb,?_⟩
      apply Subtype.ext
      exact (he ⟨b,outer hb⟩).trans hbx
    · rintro ⟨b,hb,hbx⟩
      refine ⟨b,hb,?_⟩
      exact (he b).symm.trans (congrArg Subtype.val hbx)
  have hKR : IsClosed ((Subtype.val : M → E3) ⁻¹' KR) := by
    have hh : (Subtype.val : M → E3) ⁻¹' KR=
        ((Subtype.val : M → E3) ⁻¹' (Ξ '' T))ᶜ := by
      ext x
      simp only [mem_preimage,Set.mem_sdiff,mem_compl_iff,KR]
      exact and_iff_right x.property
    rw [hh,himg]
    exact ((graphChartToSurface_isOpenMap hK.isClosed e) U hU).isClosed_compl
  obtain ⟨C,hC,hCM,hKC,hCb⟩ := original_graph_bounded_parameter_image_compact tails hp hK hKM hWc e he hdec R
  have hsub : KR⊆C := by
    intro x hx
    by_cases hxK : x∈K
    · exact hKC hxK
    · let b : W := e.symm ⟨x,hx.1,hxK⟩
      have hb : Ξ b=x := (he b).symm.trans (congrArg Subtype.val (e.apply_symm_apply ⟨x,hx.1,hxK⟩))
      have hT' : (b:ℝ × ℝ)∉T := fun hn => hx.2 ⟨b,hn,hb⟩
      rw [← hb]
      exact hCb b b.property (bound b b.property hT')
  have hCp : IsCompact ((Subtype.val : M → E3) ⁻¹' C) :=
    Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hC (by simpa using hCM)
  have hcomp := hCp.of_isClosed_subset hKR (preimage_mono hsub)
  have hKRrange : KR⊆range (Subtype.val : M → E3) := by
    intro x hx
    exact ⟨⟨x,hx.1⟩,rfl⟩
  have hh := hcomp.image continuous_subtype_val
  rwa [image_preimage_eq_of_subset hKRrange] at hh

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paperParameterNorm_sq
#print axioms TwoAxisHelicoid.Paper.original_graph_open_complement_compact
