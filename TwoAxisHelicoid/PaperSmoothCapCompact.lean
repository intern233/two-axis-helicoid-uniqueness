import TwoAxisHelicoid.PaperSmoothCapBall

/-! Exact compact-set preservation and transport under actual smooth
ambient coordinates. These retain both the image intersection and the
pointwise identity, as required for a compact cap of a given surface. -/

noncomputable section
namespace TwoAxisHelicoid
open Real Set Topology
open scoped ContDiff Manifold
set_option maxHeartbeats 1200000

theorem HasHelicoidC1End.exists_smooth_cap_preserving_compact
    {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    {p : M} {X₀ : M → HelicoidTubeCoordinates}
    (hEnd : HasHelicoidC1End (fun q : {q : M // q≠p} => X₀ q.1))
    (hX : IsProperMap (fun q : {q : M // q≠p} => X₀ q.1))
    (hXi : Function.Injective (fun q : {q : M // q≠p} => X₀ q.1))
    (hfinite : ∀ x≠p,∃ e : OpenPartialHomeomorph M (ℝ×ℝ),
      RegularImmersionChart X₀ e ∧ p∉e.source ∧ x∈e.source)
    {K : Set HelicoidTubeCoordinates} (hK : IsCompact K) :
    ∃ (F : M → HelicoidTubeCoordinates) (cs : ChartedSpace (ℝ×ℝ) M),letI:=cs
      IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ M ∧ IsClosedEmbedding F ∧
      ContMDiff 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,HelicoidTubeCoordinates) ∞ F ∧
      (∀ x,Function.Injective (mfderiv 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,HelicoidTubeCoordinates) F x)) ∧
      (range F ∩ K=range (fun q : {q : M // q≠p} => X₀ q.1) ∩ K) ∧
      (∀ q : {q : M // q≠p},X₀ q.1∈K → F q.1=X₀ q.1) ∧ F p∉K := by
  obtain ⟨L,hL⟩ := (hK.image ambientRadiusSq_continuous).isBounded.exists_norm_le
  let r := |L|+1
  have hr : 0<r := by dsimp [r];positivity
  have hKB : K⊆capEuclideanBall r := by
    intro y hy
    have hb := hL _ ⟨y,hy,rfl⟩
    have hl := le_abs_self (ambientRadiusSq y)
    rw [Real.norm_eq_abs] at hb
    change ambientRadiusSq y<(|L|+1)^2
    nlinarith [le_abs_self L,abs_nonneg L,sq_nonneg (|L|)]
  obtain ⟨F,cs,hm,he,hs,hi,hB,hfix,hp⟩ := hEnd.exists_smooth_cap_preserving_ball hX hXi hfinite hr
  refine ⟨F,cs,hm,he,hs,hi,?_,fun q hq => hfix q (hKB hq),fun h => hp (hKB h)⟩
  ext y
  constructor
  · intro hy
    exact ⟨((Set.ext_iff.mp hB y).mp ⟨hy.1,hKB hy.2⟩).1,hy.2⟩
  · intro hy
    exact ⟨((Set.ext_iff.mp hB y).mpr ⟨hy.1,hKB hy.2⟩).1,hy.2⟩

theorem cap_coordinate_change_fderiv_injective {A B : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    (D : A ≃ₜ B) (hD : ContDiff ℝ ∞ D) (hDi : ContDiff ℝ ∞ D.symm) (x : A) :
    Function.Injective (fderiv ℝ D x) := by
  have hc : (fderiv ℝ D.symm (D x)).comp (fderiv ℝ D x)=ContinuousLinearMap.id ℝ A := by
    rw [← fderiv_comp x (hDi.differentiable (by simp) _) (hD.differentiable (by simp) _)]
    have he : D.symm ∘ D=id := funext D.symm_apply_apply
    rw [he,fderiv_id]
  intro v w hvw
  have h := congrArg (fderiv ℝ D.symm (D x)) hvw
  simpa only [← ContinuousLinearMap.comp_apply,hc,ContinuousLinearMap.id_apply] using h

theorem cap_regular_chart_coordinate_change {M A B : Type*} [TopologicalSpace M]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    {F : M → A} {e : OpenPartialHomeomorph M (ℝ×ℝ)} (he : RegularImmersionChart F e)
    (D : A ≃ₜ B) (hD : ContDiff ℝ ∞ D) (hDi : ContDiff ℝ ∞ D.symm) :
    RegularImmersionChart (D ∘ F) e := by
  intro y hy
  obtain ⟨hf,hfi⟩ := he y hy
  refine ⟨hD.contDiffAt.comp y hf,?_⟩
  change Function.Injective (fderiv ℝ (D ∘ (F ∘ e.symm)) y)
  rw [fderiv_comp y (hD.differentiable (by simp) _) (hf.differentiableAt (by simp))]
  exact (cap_coordinate_change_fderiv_injective D hD hDi _).comp hfi

/-- A genuine ambient diffeomorphism transports the compact cap back
without losing the entire intersection with the prescribed compact set. -/
theorem smooth_helicoidal_cap_in_original_coordinates
    {M E : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : M} {X₀ : M → E} (A : E ≃ₜ HelicoidTubeCoordinates)
    (hA : ContDiff ℝ ∞ A) (hAi : ContDiff ℝ ∞ A.symm)
    (hEnd : HasHelicoidC1End (fun q : {q : M // q≠p} => A (X₀ q.1)))
    (hX : IsProperMap (fun q : {q : M // q≠p} => X₀ q.1))
    (hXi : Function.Injective (fun q : {q : M // q≠p} => X₀ q.1))
    (hfinite : ∀ x≠p,∃ e : OpenPartialHomeomorph M (ℝ×ℝ),
      RegularImmersionChart X₀ e ∧ p∉e.source ∧ x∈e.source)
    {K : Set E} (hK : IsCompact K) :
    ∃ (F : M → E) (cs : ChartedSpace (ℝ×ℝ) M),letI:=cs
      IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ M ∧ IsClosedEmbedding F ∧
      ContMDiff 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,E) ∞ F ∧
      (∀ x,Function.Injective (mfderiv 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,E) F x)) ∧
      (range F ∩ K=range (fun q : {q : M // q≠p} => X₀ q.1) ∩ K) ∧
      (∀ q : {q : M // q≠p},X₀ q.1∈K → F q.1=X₀ q.1) ∧ F p∉K := by
  have hf : ∀ x≠p,∃ e : OpenPartialHomeomorph M (ℝ×ℝ),
      RegularImmersionChart (A ∘ X₀) e ∧ p∉e.source ∧ x∈e.source := by
    intro x hx
    obtain ⟨e,he,hpe,hxe⟩ := hfinite x hx
    exact ⟨e,cap_regular_chart_coordinate_change he A hA hAi,hpe,hxe⟩
  obtain ⟨G,cs,hm,he,hs,hi,hKG,hfix,hp⟩ := hEnd.exists_smooth_cap_preserving_compact (X₀:=A ∘ X₀)
    (A.isProperMap.comp hX) (A.injective.comp hXi) hf (hK.image A.continuous)
  let _ := cs
  let _ := hm
  let F := A.symm ∘ G
  have hfixF (q : {q : M // q≠p}) (hq : X₀ q.1∈K) : F q.1=X₀ q.1 := by
    change A.symm (G q.1)=X₀ q.1
    rw [hfix q (mem_image_of_mem A hq)]
    exact A.symm_apply_apply _
  refine ⟨F,cs,hm,A.symm.isClosedEmbedding.comp he,hAi.contMDiff.comp hs,?_,?_,hfixF,?_⟩
  · intro x
    change Function.Injective (mfderiv 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,E) (A.symm ∘ G) x)
    rw [mfderiv_comp x (hAi.contMDiff.mdifferentiable (by simp) _)
      (hs.mdifferentiable (by simp) x),mfderiv_eq_fderiv]
    exact (cap_coordinate_change_fderiv_injective A.symm hAi hA _).comp (hi x)
  · ext y
    constructor
    · rintro ⟨⟨q,rfl⟩,hq⟩
      have hAq : G q∈A '' K := by
        refine ⟨F q,hq,?_⟩
        exact A.apply_symm_apply _
      have hmem := (Set.ext_iff.mp hKG (G q)).mp ⟨mem_range_self q,hAq⟩
      obtain ⟨u,hu⟩ := hmem.1
      refine ⟨⟨u,?_⟩,hq⟩
      simpa only [F,Function.comp_apply,A.symm_apply_apply] using congrArg A.symm hu
    · rintro ⟨⟨q,rfl⟩,hq⟩
      exact ⟨⟨q.1,hfixF q hq⟩,hq⟩
  · intro h
    apply hp
    exact ⟨F p,h,A.apply_symm_apply _⟩

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.HasHelicoidC1End.exists_smooth_cap_preserving_compact
#print axioms TwoAxisHelicoid.smooth_helicoidal_cap_in_original_coordinates
