import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
Normal coordinates of a surface chart and the distance coordinate.

For a chart `P : ℂ → ℝ³` with a unit normal `N` (orthogonal to the
chart differential near `z₀`), the normal map `(z, t) ↦ P z + t N z`
is a local `C²` diffeomorphism at `(z₀, t₀)` whenever
`DP(z₀) + t₀ DN(z₀)` is injective. Its inverse gives the coordinate
`τ`, for which `Dτ = ⟪N ∘ ζ, ·⟫`, `D²τ(N) = 0`, and on the orthogonal
plane `D²τ(w, w) = ⟪DN(ζ w), w⟫` with `w = (DP + t₀ DN)(Dζ w)`. With the
parallel-surface trace lemma this gives the mean-convexity trace
condition used by the conformal barrier maximum principle.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Filter Topology InnerProductSpace Function
open scoped Topology ContDiff RealInnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-- The normal map of a chart with a normal field. -/
def normalMap (P N : ℂ → 𝔼) (q : ℂ × ℝ) : 𝔼 := P q.1+q.2•N q.1

/-- The differential of the normal map. -/
def normalMapDerivative (P N : ℂ → 𝔼) (z : ℂ) (t : ℝ) : (ℂ × ℝ) →L[ℝ] 𝔼 :=
  (fderiv ℝ P z).comp (ContinuousLinearMap.fst ℝ ℂ ℝ)+
    (t•(fderiv ℝ N z).comp (ContinuousLinearMap.fst ℝ ℂ ℝ)+
      (ContinuousLinearMap.snd ℝ ℂ ℝ).smulRight (N z))

theorem normalMapDerivative_apply (P N : ℂ → 𝔼) (z : ℂ) (t : ℝ) (v : ℂ) (s : ℝ) :
    normalMapDerivative P N z t (v,s)=fderiv ℝ P z v+t•fderiv ℝ N z v+s•N z := by
  simp only [normalMapDerivative,_root_.add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd',_root_.smul_apply,
    ContinuousLinearMap.smulRight_apply]
  rw [add_assoc]

theorem normalMap_hasFDerivAt {P N : ℂ → 𝔼} {z : ℂ} {t : ℝ}
    (hP : DifferentiableAt ℝ P z) (hN : DifferentiableAt ℝ N z) :
    HasFDerivAt (normalMap P N) (normalMapDerivative P N z t) (z,t) := by
  have h1 : HasFDerivAt (fun q : ℂ × ℝ => P q.1)
      ((fderiv ℝ P z).comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) (z,t) :=
    hP.hasFDerivAt.comp (z,t) hasFDerivAt_fst
  have h2 : HasFDerivAt (fun q : ℂ × ℝ => N q.1)
      ((fderiv ℝ N z).comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) (z,t) :=
    hN.hasFDerivAt.comp (z,t) hasFDerivAt_fst
  have h3 : HasFDerivAt (fun q : ℂ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℂ ℝ) (z,t) :=
    hasFDerivAt_snd
  exact h1.add (h3.smul h2)

/-- Orthogonality of the normal and its derivative, from unit length. -/
theorem unit_normal_derivative_orthogonal {N : ℂ → 𝔼} {z : ℂ}
    (unit : ∀ᶠ y in 𝓝 z,‖N y‖=1) (hN : DifferentiableAt ℝ N z) (v : ℂ) :
    ⟪N z,fderiv ℝ N z v⟫=0 := by
  have const : (fun y => ‖N y‖^2) =ᶠ[𝓝 z] fun _ => (1:ℝ) := by
    filter_upwards [unit] with y hy
    rw [hy,one_pow]
  have deriv := hN.hasFDerivAt.norm_sq
  have zero := deriv.congr_of_eventuallyEq const.symm
  have unique := zero.unique (hasFDerivAt_const (1:ℝ) z)
  have applied := congrArg (fun L : ℂ →L[ℝ] ℝ => L v) unique
  simp only [_root_.zero_apply,_root_.smul_apply,ContinuousLinearMap.comp_apply,
    innerSL_apply_apply,nsmul_eq_mul] at applied
  push_cast at applied
  linarith

theorem finrank_complex_prod_real : Module.finrank ℝ (ℂ × ℝ)=Module.finrank ℝ 𝔼 := by
  rw [Module.finrank_prod,Complex.finrank_real_complex,Module.finrank_self,
    finrank_euclideanSpace_fin]

/-- Injectivity of the differential of the normal map. -/
theorem normalMapDerivative_injective {P N : ℂ → 𝔼} {z : ℂ} {t : ℝ}
    (unit : ‖N z‖=1) (tangent : ∀ v,⟪N z,fderiv ℝ P z v⟫=0)
    (normalDerivative : ∀ v,⟪N z,fderiv ℝ N z v⟫=0)
    (parallel : Injective (fderiv ℝ P z+t•fderiv ℝ N z)) :
    Injective (normalMapDerivative P N z t) := by
  refine (injective_iff_map_eq_zero (normalMapDerivative P N z t)).mpr ?_
  intro q hq
  obtain ⟨v,s⟩ := q
  rw [normalMapDerivative_apply] at hq
  have hs : s=0 := by
    have := congrArg (fun x => ⟪N z,x⟫) hq
    simp only [inner_add_right,real_inner_smul_right,tangent,normalDerivative,
      real_inner_self_eq_norm_sq,unit,inner_zero_right] at this
    linarith
  rw [hs,zero_smul,add_zero] at hq
  have hv : v=0 := parallel (by
    rw [_root_.add_apply,map_zero]
    simpa using hq)
  rw [hv,hs]
  rfl

/-- The local distance coordinate of a chart with unit normal, with its
first and second derivatives near the center. -/
structure NormalCoordinateData (P N : ℂ → 𝔼) (z₀ : ℂ) (t₀ : ℝ) (n : WithTop ℕ∞) where
  ζ : 𝔼 → ℂ
  τ : 𝔼 → ℝ
  center_ζ : ζ (P z₀+t₀•N z₀)=z₀
  center_τ : τ (P z₀+t₀•N z₀)=t₀
  smooth_τ : ∀ᶠ x in 𝓝 (P z₀+t₀•N z₀),ContDiffAt ℝ n τ x
  smooth_ζ : ∀ᶠ x in 𝓝 (P z₀+t₀•N z₀),ContDiffAt ℝ n ζ x
  left : ∀ᶠ q in 𝓝 (z₀,t₀),τ (normalMap P N q)=q.2 ∧ ζ (normalMap P N q)=q.1
  right : ∀ᶠ x in 𝓝 (P z₀+t₀•N z₀),normalMap P N (ζ x,τ x)=x
  gradient : ∀ᶠ x in 𝓝 (P z₀+t₀•N z₀),fderiv ℝ τ x=innerSL ℝ (N (ζ x))
  hessian : ∀ᶠ x in 𝓝 (P z₀+t₀•N z₀),∀ w,
    fderiv ℝ (fderiv ℝ τ) x w=innerSL ℝ (fderiv ℝ N (ζ x) (fderiv ℝ ζ x w))
  normal_ζ : ∀ᶠ x in 𝓝 (P z₀+t₀•N z₀),fderiv ℝ ζ x (N (ζ x))=0
  tangent_ζ : ∀ᶠ x in 𝓝 (P z₀+t₀•N z₀),∀ w,⟪N (ζ x),w⟫=0 →
    w=fderiv ℝ P (ζ x) (fderiv ℝ ζ x w)+τ x•fderiv ℝ N (ζ x) (fderiv ℝ ζ x w)

set_option maxHeartbeats 1000000 in
/-- Inverse function theorem for the normal map, with the gradient and
Hessian of the distance coordinate near the center. -/
theorem normal_coordinate_data {P N : ℂ → 𝔼} {z₀ : ℂ} {t₀ : ℝ} {n : WithTop ℕ∞}
    (hn : 2≤n) (smoothNearP : ∀ᶠ z in 𝓝 z₀,ContDiffAt ℝ n P z)
    (smoothNearN : ∀ᶠ z in 𝓝 z₀,ContDiffAt ℝ n N z)
    (unit : ∀ᶠ z in 𝓝 z₀,‖N z‖=1)
    (tangent : ∀ᶠ z in 𝓝 z₀,∀ v,⟪N z,fderiv ℝ P z v⟫=0)
    (parallel : Injective (fderiv ℝ P z₀+t₀•fderiv ℝ N z₀)) :
    Nonempty (NormalCoordinateData P N z₀ t₀ n) := by
  have n0 : n≠0 := by
    intro h
    rw [h] at hn
    exact absurd hn (by decide)
  have smoothP := smoothNearP.self_of_nhds
  have smoothN := smoothNearN.self_of_nhds
  have hfst : Tendsto (fun q : ℂ × ℝ => q.1) (𝓝 (z₀,t₀)) (𝓝 z₀) :=
    continuous_fst.tendsto (z₀,t₀)
  have smoothP2 := smoothP.of_le hn
  have smoothN2 := smoothN.of_le hn
  have nearP : ∀ᶠ z in 𝓝 z₀,DifferentiableAt ℝ P z :=
    (smoothP2.eventually (by simp)).mono fun z h => h.differentiableAt (by norm_num)
  have nearN : ∀ᶠ z in 𝓝 z₀,DifferentiableAt ℝ N z :=
    (smoothN2.eventually (by simp)).mono fun z h => h.differentiableAt (by norm_num)
  have unitNear := unit.eventually_nhds
  have normalNear : ∀ᶠ z in 𝓝 z₀,∀ v,⟪N z,fderiv ℝ N z v⟫=0 := by
    filter_upwards [unitNear,nearN] with z hu hd
    exact unit_normal_derivative_orthogonal hu hd
  have injective := normalMapDerivative_injective (z := z₀) (t := t₀) unit.self_of_nhds
    tangent.self_of_nhds normalNear.self_of_nhds parallel
  let L := normalMapDerivative P N z₀ t₀
  let e : (ℂ × ℝ) ≃L[ℝ] 𝔼 :=
    (LinearMap.linearEquivOfInjective (L : (ℂ × ℝ) →ₗ[ℝ] 𝔼) injective
      finrank_complex_prod_real).toContinuousLinearEquiv
  have he : (e : (ℂ × ℝ) →L[ℝ] 𝔼)=L := by
    ext q
    · rfl
    · rfl
  have smoothMap : ContDiffAt ℝ n (normalMap P N) (z₀,t₀) :=
    (smoothP.comp (z₀,t₀) contDiffAt_fst).add
      (contDiffAt_snd.smul (smoothN.comp (z₀,t₀) contDiffAt_fst))
  have derivative : HasFDerivAt (normalMap P N) (e : (ℂ × ℝ) →L[ℝ] 𝔼) (z₀,t₀) := by
    rw [he]
    exact normalMap_hasFDerivAt nearP.self_of_nhds nearN.self_of_nhds
  have strict := smoothMap.hasStrictFDerivAt' derivative n0
  let g := smoothMap.localInverse derivative n0
  have smoothG : ContDiffAt ℝ n g (P z₀+t₀•N z₀) :=
    smoothMap.to_localInverse derivative n0
  have smoothG2 := smoothG.of_le hn
  have rightG : ∀ᶠ x in 𝓝 (P z₀+t₀•N z₀),normalMap P N (g x)=x :=
    strict.eventually_right_inverse
  have leftG : ∀ᶠ q in 𝓝 (z₀,t₀),g (normalMap P N q)=q :=
    strict.eventually_left_inverse
  have gCenter : g (P z₀+t₀•N z₀)=(z₀,t₀) := strict.localInverse_apply_image
  have tendstoG : Tendsto g (𝓝 (P z₀+t₀•N z₀)) (𝓝 (z₀,t₀)) := by
    have := smoothG.continuousAt.tendsto
    rwa [gCenter] at this
  let ζ := fun x => (g x).1
  let τ := fun x => (g x).2
  -- Points near the center have good coordinates.
  have goodNear : ∀ᶠ x in 𝓝 (P z₀+t₀•N z₀),
      DifferentiableAt ℝ g x ∧ (∀ᶠ y in 𝓝 x,normalMap P N (g y)=y) ∧
      (∀ᶠ q in 𝓝 (g x),g (normalMap P N q)=q) ∧
      DifferentiableAt ℝ P (g x).1 ∧ DifferentiableAt ℝ N (g x).1 ∧
      (∀ v,⟪N (g x).1,fderiv ℝ P (g x).1 v⟫=0) ∧
      (∀ v,⟪N (g x).1,fderiv ℝ N (g x).1 v⟫=0) ∧ ‖N (g x).1‖=1 := by
    have dG := (smoothG2.eventually (by simp)).mono fun x h => h.differentiableAt (by norm_num)
    have base : ∀ᶠ q in 𝓝 (z₀,t₀),DifferentiableAt ℝ P q.1 ∧ DifferentiableAt ℝ N q.1 ∧
        (∀ v,⟪N q.1,fderiv ℝ P q.1 v⟫=0) ∧ (∀ v,⟪N q.1,fderiv ℝ N q.1 v⟫=0) ∧ ‖N q.1‖=1 := by
      have := (nearP.and (nearN.and (tangent.and (normalNear.and unit))))
      exact hfst.eventually this
    filter_upwards [dG,rightG.eventually_nhds,tendstoG.eventually leftG.eventually_nhds,
      tendstoG.eventually base] with x h1 h2 h3 h4
    exact ⟨h1,h2,h3,h4.1,h4.2.1,h4.2.2.1,h4.2.2.2.1,h4.2.2.2.2⟩
  -- The two chain identities at good points.
  have chains : ∀ᶠ x in 𝓝 (P z₀+t₀•N z₀),
      (normalMapDerivative P N (g x).1 (g x).2).comp (fderiv ℝ g x)=ContinuousLinearMap.id ℝ 𝔼 ∧
      ∀ q,fderiv ℝ g x (normalMapDerivative P N (g x).1 (g x).2 q)=q := by
    filter_upwards [goodNear] with x ⟨dg,rinv,linv,dP,dN,_,_,_⟩
    have hΦ := normalMap_hasFDerivAt (t := (g x).2) dP dN
    refine ⟨?_,?_⟩
    · have h1 : HasFDerivAt (normalMap P N ∘ g)
          ((normalMapDerivative P N (g x).1 (g x).2).comp (fderiv ℝ g x)) x :=
        hΦ.comp x dg.hasFDerivAt
      have h2 : HasFDerivAt (normalMap P N ∘ g) (ContinuousLinearMap.id ℝ 𝔼) x :=
        (hasFDerivAt_id x).congr_of_eventuallyEq rinv
      exact h1.unique h2
    · intro q
      have back : normalMap P N (g x)=x := rinv.self_of_nhds
      have dgAt : HasFDerivAt g (fderiv ℝ g x) (normalMap P N (g x)) := by
        rw [back]; exact dg.hasFDerivAt
      have h1 : HasFDerivAt (g ∘ normalMap P N)
          ((fderiv ℝ g x).comp (normalMapDerivative P N (g x).1 (g x).2)) (g x) :=
        dgAt.comp (g x) hΦ
      have h2 : HasFDerivAt (g ∘ normalMap P N) (ContinuousLinearMap.id ℝ (ℂ × ℝ)) (g x) :=
        (hasFDerivAt_id (g x)).congr_of_eventuallyEq linv
      have := congrArg (fun T : (ℂ × ℝ) →L[ℝ] (ℂ × ℝ) => T q) (h1.unique h2)
      simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply] using this
  have gradientNear : ∀ᶠ x in 𝓝 (P z₀+t₀•N z₀),fderiv ℝ τ x=innerSL ℝ (N (ζ x)) := by
    filter_upwards [goodNear,chains] with x ⟨dg,_,_,_,_,tan,nor,un⟩ ⟨chain,_⟩
    have dτ : HasFDerivAt τ ((ContinuousLinearMap.snd ℝ ℂ ℝ).comp (fderiv ℝ g x)) x :=
      hasFDerivAt_snd.comp x dg.hasFDerivAt
    rw [dτ.fderiv]
    ext w
    have hw := congrArg (fun L : 𝔼 →L[ℝ] 𝔼 => L w) chain
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply] at hw
    obtain ⟨q,hq⟩ : ∃ q,q=fderiv ℝ g x w := ⟨_,rfl⟩
    rw [← hq] at hw
    obtain ⟨v,s⟩ := q
    rw [normalMapDerivative_apply] at hw
    change ((ContinuousLinearMap.snd ℝ ℂ ℝ).comp (fderiv ℝ g x)) w=⟪N (g x).1,w⟫
    rw [ContinuousLinearMap.comp_apply,← hq,ContinuousLinearMap.coe_snd']
    have value : ⟪N (g x).1,w⟫=s := by
      rw [← hw]
      simp only [inner_add_right,real_inner_smul_right,tan,nor,real_inner_self_eq_norm_sq,un]
      ring
    rw [value]
  have smoothζ : ContDiffAt ℝ n ζ (P z₀+t₀•N z₀) := contDiffAt_fst.comp _ smoothG
  have nearζ : ∀ᶠ x in 𝓝 (P z₀+t₀•N z₀),DifferentiableAt ℝ ζ x :=
    ((smoothζ.of_le hn).eventually (by simp)).mono fun x h => h.differentiableAt (by norm_num)
  have hessianNear : ∀ᶠ x in 𝓝 (P z₀+t₀•N z₀),∀ w,
      fderiv ℝ (fderiv ℝ τ) x w=innerSL ℝ (fderiv ℝ N (ζ x) (fderiv ℝ ζ x w)) := by
    filter_upwards [gradientNear.eventually_nhds,nearζ,goodNear] with x hgrad hζ ⟨_,_,_,_,dN,_⟩
    intro w
    have hg : fderiv ℝ τ =ᶠ[𝓝 x] fun y => innerSL ℝ (N (ζ y)) := hgrad
    have composite : HasFDerivAt (fun y => innerSL ℝ (N (ζ y)))
        ((innerSL ℝ).comp ((fderiv ℝ N (ζ x)).comp (fderiv ℝ ζ x))) x :=
      (innerSL ℝ : 𝔼 →L[ℝ] 𝔼 →L[ℝ] ℝ).hasFDerivAt.comp x (dN.hasFDerivAt.comp x hζ.hasFDerivAt)
    rw [hg.fderiv_eq,composite.fderiv]
    rfl
  have normalNearζ : ∀ᶠ x in 𝓝 (P z₀+t₀•N z₀),fderiv ℝ ζ x (N (ζ x))=0 := by
    filter_upwards [goodNear,chains] with x ⟨dg,_,_,_,_,_,_,_⟩ ⟨_,inverse⟩
    have dζ : HasFDerivAt ζ ((ContinuousLinearMap.fst ℝ ℂ ℝ).comp (fderiv ℝ g x)) x :=
      hasFDerivAt_fst.comp x dg.hasFDerivAt
    rw [dζ.fderiv,ContinuousLinearMap.comp_apply]
    have hN : normalMapDerivative P N (g x).1 (g x).2 (0,1)=N (ζ x) := by
      rw [normalMapDerivative_apply]
      simp [ζ]
    rw [← hN,inverse]
    rfl
  have tangentNear : ∀ᶠ x in 𝓝 (P z₀+t₀•N z₀),∀ w,⟪N (ζ x),w⟫=0 →
      w=fderiv ℝ P (ζ x) (fderiv ℝ ζ x w)+τ x•fderiv ℝ N (ζ x) (fderiv ℝ ζ x w) := by
    filter_upwards [goodNear,chains] with x ⟨dg,_,_,_,_,tan,nor,un⟩ ⟨chain,_⟩
    intro w hw
    have dζ : HasFDerivAt ζ ((ContinuousLinearMap.fst ℝ ℂ ℝ).comp (fderiv ℝ g x)) x :=
      hasFDerivAt_fst.comp x dg.hasFDerivAt
    rw [dζ.fderiv,ContinuousLinearMap.comp_apply]
    have hw' := congrArg (fun L : 𝔼 →L[ℝ] 𝔼 => L w) chain
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply] at hw'
    obtain ⟨q,hq⟩ : ∃ q,q=fderiv ℝ g x w := ⟨_,rfl⟩
    rw [← hq] at hw' ⊢
    obtain ⟨v,s⟩ := q
    rw [normalMapDerivative_apply] at hw'
    have sZero : s=0 := by
      have := congrArg (fun y => ⟪N (g x).1,y⟫) hw'
      change ⟪N (g x).1,_⟫=⟪N (ζ x),w⟫ at this
      rw [hw] at this
      simp only [inner_add_right,real_inner_smul_right,tan,nor,real_inner_self_eq_norm_sq,
        un] at this
      linarith
    rw [sZero,zero_smul,add_zero] at hw'
    exact hw'.symm
  -- Smoothness of the inverse at every point near the center.
  let H := smoothMap.toOpenPartialHomeomorph (normalMap P N) derivative n0
  have coe : (H : ℂ × ℝ → 𝔼)=normalMap P N :=
    ContDiffAt.toOpenPartialHomeomorph_coe smoothMap derivative n0
  have targetNear : ∀ᶠ x in 𝓝 (P z₀+t₀•N z₀),x∈H.target :=
    H.open_target.mem_nhds (smoothMap.image_mem_toOpenPartialHomeomorph_target derivative n0)
  have smoothNear : ∀ᶠ x in 𝓝 (P z₀+t₀•N z₀),ContDiffAt ℝ n g x := by
    filter_upwards [targetNear,chains,
      tendstoG.eventually (hfst.eventually (smoothNearP.and smoothNearN))] with x hx ⟨_,inverse⟩ hs
    obtain ⟨sP,sN⟩ := hs
    have injx : Injective (normalMapDerivative P N (g x).1 (g x).2) := fun a b hab => by
      have := congrArg (fderiv ℝ g x) hab
      rwa [inverse,inverse] at this
    let ex : (ℂ × ℝ) ≃L[ℝ] 𝔼 :=
      (LinearMap.linearEquivOfInjective
        (normalMapDerivative P N (g x).1 (g x).2 : (ℂ × ℝ) →ₗ[ℝ] 𝔼) injx
        finrank_complex_prod_real).toContinuousLinearEquiv
    have hex : (ex : (ℂ × ℝ) →L[ℝ] 𝔼)=normalMapDerivative P N (g x).1 (g x).2 := by
      ext q
      · rfl
      · rfl
    have dΦ : HasFDerivAt (H : ℂ × ℝ → 𝔼) (ex : (ℂ × ℝ) →L[ℝ] 𝔼) (H.symm x) := by
      rw [coe,hex]
      exact normalMap_hasFDerivAt ((sP.of_le hn).differentiableAt (by norm_num))
        ((sN.of_le hn).differentiableAt (by norm_num))
    have sΦ : ContDiffAt ℝ n (H : ℂ × ℝ → 𝔼) (H.symm x) := by
      rw [coe]
      exact (sP.comp (g x) contDiffAt_fst).add (contDiffAt_snd.smul (sN.comp (g x) contDiffAt_fst))
    exact H.contDiffAt_symm hx dΦ sΦ
  refine ⟨⟨ζ,τ,?_,?_,?_,?_,?_,rightG,gradientNear,hessianNear,normalNearζ,tangentNear⟩⟩
  · show (g (P z₀+t₀•N z₀)).1=z₀
    rw [gCenter]
  · show (g (P z₀+t₀•N z₀)).2=t₀
    rw [gCenter]
  · exact smoothNear.mono fun x h => contDiffAt_snd.comp x h
  · exact smoothNear.mono fun x h => contDiffAt_fst.comp x h
  · filter_upwards [leftG] with q hq
    exact ⟨by simp [τ,hq],by simp [ζ,hq]⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.normal_coordinate_data
