import TwoAxisHelicoid.PaperClassTheorem
import TwoAxisHelicoid.PaperHelicoidEmbedding

/-! Lemma 3.6 for the original graph parametrization and an arbitrary
one-ended subset of Euclidean space. No smoothness, minimality or proper
embedding of the entire surface is assumed. Compactness of bounded
parameter pieces follows from the one-end topology and the actual graph
decay, even though the original parameter domain need not be round. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Metric Topology Bornology
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1800000

theorem original_graph_bounded_parameter_image_compact
    {M K : Set E3} {W : Set (ℝ × ℝ)} {u : ℝ × ℝ → ℝ} {p : ℝ}
    (tails : HasConnectedCompactTails M) (hp : p≠0)
    (hK : IsCompact K) (hKM : K⊆M) (hWc : IsCompact Wᶜ)
    (e : W ≃ₜ (M\K : Set E3))
    (he : ∀ b : W,(e b : E3)=helicoidMap p b+u b • helicoidNormal p b)
    (hdec : Tendsto (fun b => |u b|+helicoidGradNorm p u b)
      (cobounded (ℝ × ℝ)⊓𝓟 W) (𝓝 0)) (A : ℝ) :
    ∃ C : Set E3,IsCompact C ∧ C⊆M ∧ K⊆C ∧
      ∀ b∈W,‖b‖≤A → helicoidMap p b+u b • helicoidNormal p b∈C := by
  classical
  let S : Set M := {x | (x:E3)∉K}
  have core : IsCompact Sᶜ := by
    have hh : Sᶜ=(Subtype.val : M → E3) ⁻¹' K := by ext x;simp [S]
    rw [hh]
    exact Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hK (by simpa using hKM)
  obtain ⟨R₂,hR₂⟩ := hWc.isBounded.subset_closedBall (0:ℝ × ℝ)
  have hb0 : ((R₂+1,0):ℝ × ℝ)∈W := by
    by_contra hn
    have hh := hR₂ hn
    rw [mem_closedBall,dist_zero_right] at hh
    have hl : R₂+1≤‖((R₂+1,0):ℝ × ℝ)‖ := by
      simp only [Prod.norm_def,Real.norm_eq_abs,norm_zero]
      exact (le_abs_self _).trans (le_max_left _ _)
    linarith
  let b0 : W := ⟨_,hb0⟩
  let lift : ℝ × ℝ → M := fun b =>
    if hb : b∈W then ⟨e ⟨b,hb⟩,(e ⟨b,hb⟩).property.1⟩
    else ⟨e b0,(e b0).property.1⟩
  let pr : M → ℝ × ℝ := fun x =>
    if hx : (x:E3)∉K then (e.symm ⟨x,x.property,hx⟩ : ℝ × ℝ) else 0
  have liftE (b : ℝ × ℝ) (hb : b∈W) :
      (lift b:E3)=(e ⟨b,hb⟩:E3) := by simp only [lift,dite_eq_left hb]
  have prE (x : M) (hx : x∈S) : pr x=(e.symm ⟨x,x.property,hx⟩:ℝ × ℝ) := dite_eq_left hx
  have cp : ContinuousOn pr S := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hc : Continuous (fun x : S => (⟨x.1,x.1.property,x.property⟩ : (M\K:Set E3))) :=
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    have hh := continuous_subtype_val.comp (e.symm.continuous.comp hc)
    apply hh.congr
    intro x
    exact (prE x.1 x.property).symm
  have cl : ContinuousOn lift W := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hh : Continuous (fun b : W => (⟨e b,(e b).property.1⟩ : M)) :=
      (continuous_subtype_val.comp e.continuous).subtype_mk _
    apply hh.congr
    intro b
    simp only [Set.domRestrict_apply,lift,dite_eq_left b.property]
  have pl (b : ℝ × ℝ) (hb : b∈W) : pr (lift b)=b := by
    have hS : lift b∈S := by change (lift b:E3)∉K;rw [liftE b hb];exact (e ⟨b,hb⟩).property.2
    rw [prE (lift b) hS]
    have hh : (⟨(lift b:E3),(lift b).property,hS⟩ : (M\K:Set E3))=e ⟨b,hb⟩ :=
      Subtype.ext (liftE b hb)
    rw [hh,e.symm_apply_apply]
  have lp (x : M) (hx : x∈S) : lift (pr x)=x := by
    have hW : pr x∈W := by rw [prE x hx];exact (e.symm _).property
    apply Subtype.ext
    rw [liftE (pr x) hW]
    have hh : (⟨pr x,hW⟩ : W)=e.symm ⟨x,x.property,hx⟩ := Subtype.ext (prE x hx)
    rw [hh,e.apply_symm_apply]
  have far : ∀ C : Set M,IsCompact C → ∃ D : ℝ,∀ b∈W,D<‖b‖ → lift b∉C := by
    intro C hC
    obtain ⟨B,hB⟩ := (hC.image continuous_subtype_val).isBounded.subset_closedBall (0:E3)
    obtain ⟨R,hR⟩ := graph_decay_radius hdec 1 one_pos
    have hc : 0 < min 1 |p| := lt_min one_pos (abs_pos.mpr hp)
    refine ⟨max R ((B+1)/min 1 |p|),fun b hb hDb hbC => ?_⟩
    have hu := hR b hb ((le_max_left _ _).trans_lt hDb)
    have hl : B+1 < min 1 |p| * ‖b‖ := by
      have h := (le_max_right R ((B+1)/min 1 |p|)).trans_lt hDb
      rwa [div_lt_iff₀ hc,mul_comm] at h
    have hh := hB (mem_image_of_mem (Subtype.val : M → E3) hbC)
    rw [mem_closedBall,dist_zero_right,liftE b hb,he ⟨b,hb⟩] at hh
    have huN : ‖u b • helicoidNormal p b‖=|u b| := by
      rw [norm_smul,norm_helicoidNormal p hp,mul_one,Real.norm_eq_abs]
    have hn := norm_sub_norm_le (helicoidMap p b) (-(u b • helicoidNormal p b))
    rw [sub_neg_eq_add,norm_neg,huN] at hn
    linarith [helicoidMap_norm_lower p b]
  obtain ⟨C,hC,hescape⟩ := graph_parameter_escapes tails core hWc pr cp lift cl pl lp far A
  refine ⟨K∪(Subtype.val '' C),hK.union (hC.image continuous_subtype_val),?_,subset_union_left,?_⟩
  · rintro x (hx | ⟨y,_,rfl⟩)
    · exact hKM hx
    · exact y.property
  · intro b hb hAb
    apply Or.inr
    refine ⟨lift b,?_,(liftE b hb).trans (he ⟨b,hb⟩)⟩
    by_contra hn
    have h := (hescape (lift b) hn).2
    rw [pl b hb] at h
    exact h.not_ge hAb


theorem original_graph_displacement_bounded
    {M K : Set E3} {W : Set (ℝ × ℝ)} {u : ℝ × ℝ → ℝ} {p : ℝ}
    (tails : HasConnectedCompactTails M) (hp : p≠0)
    (hK : IsCompact K) (hKM : K⊆M) (hWc : IsCompact Wᶜ)
    (e : W ≃ₜ (M\K : Set E3))
    (he : ∀ b : W,(e b : E3)=helicoidMap p b+u b • helicoidNormal p b)
    (hdec : Tendsto (fun b => |u b|+helicoidGradNorm p u b)
      (cobounded (ℝ × ℝ)⊓𝓟 W) (𝓝 0)) :
    ∃ B : ℝ,∀ b∈W,|u b|≤B := by
  obtain ⟨R,hR⟩ := graph_decay_radius hdec 1 one_pos
  obtain ⟨C,hC,_,_,hCb⟩ := original_graph_bounded_parameter_image_compact tails hp hK hKM hWc e he hdec R
  obtain ⟨B,hB⟩ := hC.isBounded.subset_closedBall (0:E3)
  obtain ⟨D,hD⟩ := ((isCompact_closedBall (0:ℝ × ℝ) R).image
    (helicoidMap_contDiff p).continuous).isBounded.subset_closedBall (0:E3)
  refine ⟨max 1 (B+D),fun b hb => ?_⟩
  by_cases hRb : R<‖b‖
  · exact (hR b hb hRb).le.trans (le_max_left _ _)
  have hRb' : ‖b‖≤R := le_of_not_gt hRb
  have hX := hB (hCb b hb hRb')
  have hH := hD (mem_image_of_mem (helicoidMap p)
    (show b∈closedBall (0:ℝ × ℝ) R from by simpa using hRb'))
  rw [mem_closedBall,dist_zero_right] at hX hH
  have heq : |u b|=‖(helicoidMap p b+u b • helicoidNormal p b)-helicoidMap p b‖ := by
    rw [add_sub_cancel_left,norm_smul,norm_helicoidNormal p hp,mul_one,Real.norm_eq_abs]
  rw [heq]
  exact (norm_sub_le _ _).trans ((add_le_add hX hH).trans (le_max_right _ _))

theorem original_graph_parameter_escape_iff
    {M K : Set E3} {W : Set (ℝ × ℝ)} {u : ℝ × ℝ → ℝ} {p : ℝ}
    (tails : HasConnectedCompactTails M) (hp : p≠0)
    (hK : IsCompact K) (hKM : K⊆M) (hWc : IsCompact Wᶜ)
    (e : W ≃ₜ (M\K : Set E3))
    (he : ∀ b : W,(e b : E3)=helicoidMap p b+u b • helicoidNormal p b)
    (hdec : Tendsto (fun b => |u b|+helicoidGradNorm p u b)
      (cobounded (ℝ × ℝ)⊓𝓟 W) (𝓝 0))
    {ι : Type*} (l : Filter ι) (b : ι → ℝ × ℝ) (hb : ∀ j,b j∈W) :
    Tendsto (fun j => ‖helicoidMap p (b j)+u (b j) • helicoidNormal p (b j)‖) l atTop ↔
      Tendsto (fun j => ‖b j‖) l atTop := by
  constructor
  · intro hX
    apply Filter.tendsto_atTop.2
    intro A
    obtain ⟨C,hC,_,_,hCb⟩ := original_graph_bounded_parameter_image_compact tails hp hK hKM hWc e he hdec A
    obtain ⟨B,hB⟩ := hC.isBounded.subset_closedBall (0:E3)
    filter_upwards [(Filter.tendsto_atTop.1 hX) (B+1)] with j hj
    by_contra hA
    have hh := hB (hCb (b j) (hb j) (le_of_lt (lt_of_not_ge hA)))
    rw [mem_closedBall,dist_zero_right] at hh
    linarith
  · intro hb'
    apply Filter.tendsto_atTop.2
    intro A
    obtain ⟨R,hR⟩ := graph_decay_radius hdec 1 one_pos
    have hc : 0 < min 1 |p| := lt_min one_pos (abs_pos.mpr hp)
    filter_upwards [(Filter.tendsto_atTop.1 hb') (max (R+1) ((A+1)/min 1 |p|))] with j hj
    have hRj : R<‖b j‖ := by linarith [le_max_left (R+1) ((A+1)/min 1 |p|)]
    have hu := hR (b j) (hb j) hRj
    have hl : A+1 ≤ min 1 |p| * ‖b j‖ := by
      have hh := (le_max_right (R+1) ((A+1)/min 1 |p|)).trans hj
      rwa [div_le_iff₀ hc,mul_comm] at hh
    have hnorm := norm_sub_norm_le (helicoidMap p (b j)) (-(u (b j) • helicoidNormal p (b j)))
    rw [sub_neg_eq_add,norm_neg,norm_smul,norm_helicoidNormal p hp,mul_one,Real.norm_eq_abs] at hnorm
    linarith [helicoidMap_norm_lower p (b j)]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.original_graph_bounded_parameter_image_compact

#print axioms TwoAxisHelicoid.Paper.original_graph_displacement_bounded
#print axioms TwoAxisHelicoid.Paper.original_graph_parameter_escape_iff
