import TwoAxisHelicoid.PaperCapBallGeometry
import TwoAxisHelicoid.HelicoidCapSmoothAtlas

/-! A smooth compact embedded cap with exact agreement on an arbitrary
prescribed Euclidean ball. Its parameter space is the original compactification. -/

noncomputable section
namespace TwoAxisHelicoid
open Real Set Topology
open scoped ContDiff Manifold
set_option maxHeartbeats 1200000

theorem HasHelicoidC1End.exists_smooth_cap_preserving_ball
    {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    {p : M} {X₀ : M → HelicoidTubeCoordinates}
    (hEnd : HasHelicoidC1End (fun q : {q : M // q≠p} => X₀ q.1))
    (hX : IsProperMap (fun q : {q : M // q≠p} => X₀ q.1))
    (hXi : Function.Injective (fun q : {q : M // q≠p} => X₀ q.1))
    (hfinite : ∀ x≠p,∃ e : OpenPartialHomeomorph M (ℝ×ℝ),
      RegularImmersionChart X₀ e ∧ p∉e.source ∧ x∈e.source)
    {r : ℝ} (hr : 0<r) :
    ∃ (F : M → HelicoidTubeCoordinates) (cs : ChartedSpace (ℝ×ℝ) M),letI:=cs
      IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ M ∧ IsClosedEmbedding F ∧
      ContMDiff 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,HelicoidTubeCoordinates) ∞ F ∧
      (∀ x,Function.Injective (mfderiv 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,HelicoidTubeCoordinates) F x)) ∧
      (range F ∩ capEuclideanBall r=
        range (fun q : {q : M // q≠p} => X₀ q.1) ∩ capEuclideanBall r) ∧
      (∀ q : {q : M // q≠p},X₀ q.1∈capEuclideanBall r → F q.1=X₀ q.1) ∧
      F p∉capEuclideanBall r := by
  let X : {q : M // q≠p} → HelicoidTubeCoordinates := fun q => X₀ q.1
  obtain ⟨D,R,hR,hrR,hD,hDi,hDb,hexact⟩ := hEnd.cap_normalization_preserving_ball hX hr
  let Y₀ := D.symm ∘ X₀
  let A := max 1 (4*R^2)
  let H := 4*R
  have hA1 : 1≤A := le_max_left _ _
  have hAR : 4*R^2≤A := le_max_right _ _
  have hY : IsProperMap (fun q : {q : M // q≠p} => Y₀ q.1) := D.symm.isProperMap.comp hX
  have hYi : Function.Injective (fun q : {q : M // q≠p} => Y₀ q.1) := D.symm.injective.comp hXi
  have hfiniteY : ∀ x≠p,∃ e : OpenPartialHomeomorph M (ℝ×ℝ),
      RegularImmersionChart Y₀ e ∧ p∉e.source ∧ x∈e.source := by
    intro x hx
    obtain ⟨e,he,hpe,hxe⟩ := hfinite x hx
    exact ⟨e,regularImmersionChart_ambient_comp he D.symm hDi hD,hpe,hxe⟩
  obtain ⟨cs,hm,hclosed,hcap,hcapi⟩ := punctured_flat_cap_has_smooth_atlas
    hY hYi hR hA1 hAR le_rfl hexact hfiniteY
  let _ := cs
  let _ := hm
  let F₀ := puncturedCapMap p A H (fun q : {q : M // q≠p} => Y₀ q.1)
  let F := D ∘ F₀
  have hflat : ∀ y∈range (fun q : {q : M // q≠p} => Y₀ q.1),
      R^2<ambientRadiusSq y → y.1.2=0 := fun y hy hyR => (hexact y hyR).mp hy
  have hback (y : HelicoidTubeCoordinates) : D.symm y∈capEuclideanBall r ↔ y∈capEuclideanBall r := by
    simpa only [D.apply_symm_apply] using (hDb (D.symm y)).symm
  have hball (q : M) : F q∈capEuclideanBall r ↔ ∃ hq : q≠p,X₀ q∈capEuclideanBall r := by
    change D (F₀ q)∈capEuclideanBall r ↔ _
    rw [hDb]
    rw [puncturedCapMap_in_ball_iff hR hr.le hrR hA1 hAR le_rfl hflat]
    change (∃ hq : q≠p,D.symm (X₀ q)∈capEuclideanBall r) ↔ _
    simp_rw [hback]
  have hfix (q : {q : M // q≠p}) (hq : X₀ q.1∈capEuclideanBall r) : F q.1=X₀ q.1 := by
    change D (puncturedCapMap p A H (fun q : {q : M // q≠p} => Y₀ q.1) q.1)=_
    rw [puncturedCapMap_on_punctured]
    have hy : ambientRadiusSq (Y₀ q.1)≤R^2 :=
      (show ambientRadiusSq (D.symm (X₀ q.1))<r^2 from (hback _).mpr hq).le.trans
        ((sq_le_sq₀ hr.le hR.le).mpr hrR)
    rw [ambientPlaneCap_fixes_ball (by nlinarith [sq_nonneg R] : R^2≤A) hy]
    exact D.apply_symm_apply _
  refine ⟨F,cs,hm,D.isClosedEmbedding.comp hclosed,hD.contMDiff.comp hcap,?_,?_,hfix,?_⟩
  · intro x
    rw [mfderiv_comp x (hD.contMDiff.mdifferentiable (by simp) _)
      (hcap.mdifferentiable (by simp) x),mfderiv_eq_fderiv]
    exact (smooth_homeomorph_fderiv_injective D hD hDi _).comp (hcapi x)
  · ext y
    constructor
    · rintro ⟨⟨q,rfl⟩,hy⟩
      obtain ⟨hq,hqB⟩ := (hball q).mp hy
      exact ⟨⟨⟨q,hq⟩,(hfix ⟨q,hq⟩ hqB).symm⟩,hy⟩
    · rintro ⟨⟨q,rfl⟩,hy⟩
      exact ⟨⟨q.1,hfix q hy⟩,hy⟩
  · intro hp
    obtain ⟨h,_⟩ := (hball p).mp hp
    exact h rfl

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.HasHelicoidC1End.exists_smooth_cap_preserving_ball
