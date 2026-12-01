import TwoAxisHelicoid.PaperGraphParameterCompactness

/-! Restriction of the original graph chart to every sufficiently large
round exterior. The complementary set is the literal M \ Ξ(W_R), and
the new homeomorphism uses exactly the original function u. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Metric Topology Bornology
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1800000

def graphChartToSurface {M K : Set E3} {W : Set (ℝ × ℝ)}
    (e : W ≃ₜ (M\K : Set E3)) (b : W) : M := ⟨e b,(e b).property.1⟩

theorem graphChartToSurface_isOpenMap {M K : Set E3} {W : Set (ℝ × ℝ)}
    (hK : IsClosed K) (e : W ≃ₜ (M\K : Set E3)) :
    IsOpenMap (graphChartToSurface e) := by
  let Q : Set M := {x | (x:E3)∉K}
  let J : (M\K:Set E3) ≃ₜ Q := {
    toFun := fun x => ⟨⟨x,x.property.1⟩,x.property.2⟩
    invFun := fun x => ⟨x.1,x.1.property,x.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
    continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  have hQ : IsOpen Q := hK.isOpen_compl.preimage continuous_subtype_val
  exact hQ.isOpenMap_subtype_val.comp (J.isOpenMap.comp e.isOpenMap)

theorem original_graph_round_complement_compact
    {M K : Set E3} {W : Set (ℝ × ℝ)} {u : ℝ × ℝ → ℝ} {p : ℝ}
    (tails : HasConnectedCompactTails M) (hp : p≠0)
    (hK : IsCompact K) (hKM : K⊆M) (hWc : IsCompact Wᶜ)
    (e : W ≃ₜ (M\K : Set E3))
    (he : ∀ b : W,(e b : E3)=helicoidMap p b+u b • helicoidNormal p b)
    (hdec : Tendsto (fun b => |u b|+helicoidGradNorm p u b)
      (cobounded (ℝ × ℝ)⊓𝓟 W) (𝓝 0))
    (R : ℝ) (outer : {b : ℝ × ℝ | R<‖b‖}⊆W) :
    IsCompact (M\((fun b => helicoidMap p b+u b • helicoidNormal p b) '' {b | R<‖b‖})) := by
  let Ξ := fun b => helicoidMap p b+u b • helicoidNormal p b
  let T : Set (ℝ × ℝ) := {b | R<‖b‖}
  let KR := M\(Ξ '' T)
  let U : Set W := {b | R<‖(b:ℝ × ℝ)‖}
  have hU : IsOpen U := isOpen_lt continuous_const (continuous_subtype_val.norm)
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
      have hR : ‖(b:ℝ × ℝ)‖≤R := by
        by_contra hn
        exact hx.2 ⟨b,lt_of_not_ge hn,hb⟩
      rw [← hb]
      exact hCb b b.property hR
  have hCp : IsCompact ((Subtype.val : M → E3) ⁻¹' C) :=
    Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hC (by simpa using hCM)
  have hcomp := hCp.of_isClosed_subset hKR (preimage_mono hsub)
  have hKRrange : KR⊆range (Subtype.val : M → E3) := by
    intro x hx
    exact ⟨⟨x,hx.1⟩,rfl⟩
  have hh := hcomp.image continuous_subtype_val
  rwa [image_preimage_eq_of_subset hKRrange] at hh


theorem original_graph_restriction_homeomorph
    {M K : Set E3} {W T : Set (ℝ × ℝ)} {u : ℝ × ℝ → ℝ} {p : ℝ}
    (hKM : K⊆M) (e : W ≃ₜ (M\K : Set E3))
    (he : ∀ b : W,(e b : E3)=helicoidMap p b+u b • helicoidNormal p b)
    (outer : T⊆W) :
    let KR := M\((fun b => helicoidMap p b+u b • helicoidNormal p b) '' T)
    ∃ h : T ≃ₜ (M\KR : Set E3),∀ b : T,(h b : E3)=helicoidMap p b+u b • helicoidNormal p b := by
  let Ξ := fun b => helicoidMap p b+u b • helicoidNormal p b
  let KR := M\(Ξ '' T)
  change ∃ h : T ≃ₜ (M\KR : Set E3),∀ b : T,(h b : E3)=Ξ b
  have hKK : K⊆KR := by
    intro x hx
    refine ⟨hKM hx,?_⟩
    rintro ⟨b,hb,hbx⟩
    have hh := (e ⟨b,outer hb⟩).property.2
    apply hh
    rw [he ⟨b,outer hb⟩]
    change Ξ b∈K
    rwa [hbx]
  have hnotK (x : (M\KR : Set E3)) : (x:E3)∉K := fun hx => x.property.2 (hKK hx)
  let j : (M\KR : Set E3) → (M\K : Set E3) := fun x => ⟨x,x.property.1,hnotK x⟩
  have hj : Continuous j := continuous_subtype_val.subtype_mk _
  have hiT (x : (M\KR : Set E3)) : (e.symm (j x):ℝ × ℝ)∈T := by
    have him : (x:E3)∈Ξ '' T := by
      by_contra hn
      exact x.property.2 ⟨x.property.1,hn⟩
    obtain ⟨b,hb,hbx⟩ := him
    have hh : e ⟨b,outer hb⟩=j x := Subtype.ext ((he ⟨b,outer hb⟩).trans hbx)
    rw [← hh,e.symm_apply_apply]
    exact hb
  have hto (b : T) : (e ⟨b,outer b.property⟩:E3)∈M\KR := by
    refine ⟨(e ⟨b,outer b.property⟩).property.1,?_⟩
    intro hx
    exact hx.2 ⟨b,b.property,(he ⟨b,outer b.property⟩).symm⟩
  let h : T ≃ₜ (M\KR : Set E3) := {
    toFun := fun b => ⟨e ⟨b,outer b.property⟩,hto b⟩
    invFun := fun x => ⟨e.symm (j x),hiT x⟩
    left_inv := by intro b;apply Subtype.ext;exact congrArg (fun q : W => (q:ℝ × ℝ)) (e.symm_apply_apply ⟨b,outer b.property⟩)
    right_inv := by intro x;apply Subtype.ext;exact congrArg (fun q : (M\K:Set E3) => (q:E3)) (e.apply_symm_apply (j x))
    continuous_toFun := (continuous_subtype_val.comp
      (e.continuous.comp (continuous_subtype_val.subtype_mk _))).subtype_mk _
    continuous_invFun := (continuous_subtype_val.comp (e.symm.continuous.comp hj)).subtype_mk _ }
  exact ⟨h,fun b => he ⟨b,outer b.property⟩⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.original_graph_round_complement_compact

#print axioms TwoAxisHelicoid.Paper.original_graph_restriction_homeomorph
