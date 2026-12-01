import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
A maximum principle for conformal disks that are harmonic for the
conformally Euclidean metric `δ⁻² g` on the positive domain of `δ`.

In Euclidean coordinates such a disk `u` satisfies
`Δu = Σₑ (2 Dδ(∂ₑu)/δ) ∂ₑu - (|∂ₑu|²/δ) ∇δ`. If the level sets of `δ`
in the collar `{0 < δ < 1}` are mean convex (the trace of `D²δ` on every
orthonormal pair orthogonal to `∇δ` is nonpositive), `δ ≤ 1`, and the
boundary circle is mapped into `{δ = 1}`, then the whole closed disk is
mapped into `{δ = 1}`. The proof uses the strictly subharmonic
perturbation `exp(-K δ∘u) + ε|z|²` and the second derivative test, so
branch points of `u` need no separate treatment.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
namespace TwoAxisHelicoid
open Set Filter Metric Topology InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace

/-- Second directional derivative of a map on the parameter plane. -/
def planeSecondPartial {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℂ → F) (z e : ℂ) : F :=
  fderiv ℝ (fun y => fderiv ℝ f y e) z e

/-- One-variable second derivative test at a local maximum. -/
theorem second_derivative_nonpos_of_isLocalMax {g g' : ℝ → ℝ} {g'' : ℝ}
    (first : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt g (g' t) t) (second : HasDerivAt g' g'' 0)
    (maximum : IsLocalMax g 0) : g''≤0 := by
  by_contra notNonpos
  have positive : 0<g'' := lt_of_not_ge notNonpos
  have eqDeriv : deriv g =ᶠ[𝓝 0] g' := first.mono fun t h => h.deriv
  have zero : deriv g 0=0 := maximum.deriv_eq_zero
  have dd : deriv (deriv g) 0=g'' := (second.congr_of_eventuallyEq eqDeriv).deriv
  have cont : ContinuousAt g 0 := first.self_of_nhds.continuousAt
  have minimum := isLocalMin_of_deriv_deriv_pos (by rw [dd]; exact positive) zero cont
  have const : ∀ᶠ t in 𝓝 (0:ℝ), g t=g 0 := by
    filter_upwards [maximum,minimum] with t h1 h2
    exact le_antisymm h1 h2
  have vanish : g' =ᶠ[𝓝 0] fun _ => (0:ℝ) := by
    filter_upwards [const.eventually_nhds,first] with t hconst hderiv
    exact hderiv.unique ((hasDerivAt_const t (g 0)).congr_of_eventuallyEq hconst)
  have zeroDeriv : HasDerivAt (fun _ : ℝ => (0:ℝ)) g'' 0 :=
    second.congr_of_eventuallyEq vanish.symm
  have := zeroDeriv.unique (hasDerivAt_const (0:ℝ) (0:ℝ))
  linarith

/-- Along a line through a local maximum of a `C²` function on the plane,
the second directional derivative is nonpositive. -/
theorem planeSecondPartial_nonpos_of_isLocalMax {f : ℂ → ℝ} {z : ℂ}
    (smooth : ContDiffAt ℝ 2 f z) (maximum : IsLocalMax f z) (e : ℂ) :
    planeSecondPartial f z e≤0 := by
  let line : ℝ → ℂ := fun t => z+t•e
  have lineDeriv (t : ℝ) : HasDerivAt line e t := by
    have h := ((hasDerivAt_id t).smul_const e).const_add z
    rw [one_smul] at h
    exact h
  have lineZero : line 0=z := by simp [line]
  have near : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ f y :=
    (smooth.eventually (by simp)).mono fun y h => h.differentiableAt (by norm_num)
  have nearLine : ∀ᶠ t in 𝓝 (0:ℝ), DifferentiableAt ℝ f (line t) :=
    ((lineDeriv 0).continuousAt.tendsto.mono_right (by rw [lineZero])).eventually near
  have first : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt (f ∘ line) (fderiv ℝ f (line t) e) t :=
    nearLine.mono fun t h => h.hasFDerivAt.comp_hasDerivAt t (lineDeriv t)
  have partialSmooth : DifferentiableAt ℝ (fun y => fderiv ℝ f y e) z :=
    ((smooth.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
      (differentiableAt_const e)
  have second : HasDerivAt (fun t => fderiv ℝ f (line t) e) (planeSecondPartial f z e) 0 :=
    partialSmooth.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) (lineDeriv 0) lineZero.symm
  have maxLine : IsLocalMax (f ∘ line) 0 := by
    have tendsto : Tendsto line (𝓝 0) (𝓝 z) := by
      simpa [lineZero] using (lineDeriv 0).continuousAt.tendsto
    filter_upwards [tendsto.eventually maximum] with t ht
    simpa [Function.comp,lineZero] using ht
  exact second_derivative_nonpos_of_isLocalMax first second maxLine

/-- Chain rule for the second directional derivative of a composite. -/
theorem planeSecondPartial_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ψ : F → ℝ} {u : ℂ → F} {z : ℂ}
    (smoothψ : ContDiffAt ℝ 2 ψ (u z)) (smoothU : ContDiffAt ℝ 2 u z) (e : ℂ) :
    planeSecondPartial (ψ ∘ u) z e=
      fderiv ℝ (fderiv ℝ ψ) (u z) (fderiv ℝ u z e) (fderiv ℝ u z e)+
        fderiv ℝ ψ (u z) (planeSecondPartial u z e) := by
  have nearψ : ∀ᶠ x in 𝓝 (u z), DifferentiableAt ℝ ψ x :=
    (smoothψ.eventually (by simp)).mono fun x h => h.differentiableAt (by norm_num)
  have nearU : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ u y :=
    (smoothU.eventually (by simp)).mono fun y h => h.differentiableAt (by norm_num)
  have nearψU : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ ψ (u y) :=
    smoothU.continuousAt.eventually nearψ
  have germ : (fun y => fderiv ℝ (ψ ∘ u) y e) =ᶠ[𝓝 z]
      fun y => fderiv ℝ ψ (u y) (fderiv ℝ u y e) := by
    filter_upwards [nearU,nearψU] with y hu hψ
    rw [fderiv_comp y hψ hu]
    rfl
  have hA : HasFDerivAt (fun y => fderiv ℝ ψ (u y))
      ((fderiv ℝ (fderiv ℝ ψ) (u z)).comp (fderiv ℝ u z)) z :=
    (((smoothψ.fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)).hasFDerivAt).comp z
      ((smoothU.differentiableAt (by norm_num)).hasFDerivAt)
  have hV : HasFDerivAt (fun y => fderiv ℝ u y e)
      (fderiv ℝ (fun y => fderiv ℝ u y e) z) z :=
    (((smoothU.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
      (differentiableAt_const e)).hasFDerivAt
  have total := hA.clm_apply hV
  unfold planeSecondPartial
  rw [germ.fderiv_eq,total.fderiv]
  simp only [_root_.add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply]
  ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 1000000 in
omit [CompleteSpace E] in
/-- The trace of a bilinear form over a conformal pair is controlled by
its trace on the orthogonal complement of a unit vector and by the
normal components of the pair. -/
theorem conformal_pair_trace_bound (Q : E →L[ℝ] E →L[ℝ] ℝ) {M : ℝ} (bound : ‖Q‖≤M)
    {n : E} (unit : ‖n‖=1)
    (meanConvex : ∀ w₁ w₂ : E, ⟪w₁,w₂⟫=0 → ‖w₁‖=‖w₂‖ → ⟪n,w₁⟫=0 → ⟪n,w₂⟫=0 →
      Q w₁ w₁+Q w₂ w₂≤0)
    {v₁ v₂ : E} (orthogonal : ⟪v₁,v₂⟫=0) (equal : ‖v₁‖=‖v₂‖) :
    Q v₁ v₁+Q v₂ v₂≤2*M*(⟪n,v₁⟫^2+⟪n,v₂⟫^2)+
      2*M*‖v₁‖*Real.sqrt (⟪n,v₁⟫^2+⟪n,v₂⟫^2) := by
  have M0 : 0≤M := (norm_nonneg Q).trans bound
  have absMixed (x y : E) : |Q x y|≤M*‖x‖*‖y‖ := by
    calc |Q x y|=‖Q x y‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖Q‖*‖x‖*‖y‖ := Q.le_opNorm₂ x y
      _ ≤ M*‖x‖*‖y‖ := by gcongr
  have absQuad (x : E) : |Q x x|≤M*‖x‖^2 := by
    calc |Q x x|≤M*‖x‖*‖x‖ := absMixed x x
      _ = M*‖x‖^2 := by ring
  obtain ⟨α,hα⟩ : ∃ α : ℝ,α=⟪n,v₁⟫ := ⟨_,rfl⟩
  obtain ⟨β,hβ⟩ : ∃ β : ℝ,β=⟪n,v₂⟫ := ⟨_,rfl⟩
  obtain ⟨a,ha⟩ : ∃ a : ℝ,a=‖v₁‖ := ⟨_,rfl⟩
  obtain ⟨r,hr⟩ : ∃ r : ℝ,r=Real.sqrt (α^2+β^2) := ⟨_,rfl⟩
  rw [← hα,← hβ,← ha,← hr]
  have a0 : 0≤a := by rw [ha]; exact norm_nonneg _
  have r0 : 0≤r := by rw [hr]; exact Real.sqrt_nonneg _
  have rsq : r^2=α^2+β^2 := by rw [hr]; exact Real.sq_sqrt (by positivity)
  have va : ‖v₂‖=a := by rw [ha,equal]
  have i11 : ⟪v₁,v₁⟫=a^2 := by rw [ha]; exact real_inner_self_eq_norm_sq v₁
  have i22 : ⟪v₂,v₂⟫=a^2 := by rw [real_inner_self_eq_norm_sq,va]
  have i21 : ⟪v₂,v₁⟫=0 := by rw [real_inner_comm]; exact orthogonal
  rcases r0.eq_or_lt with zero | positiveR
  · have ab : α^2+β^2=0 := by rw [← rsq,← zero]; ring
    have hα0 : α=0 := by nlinarith [sq_nonneg α,sq_nonneg β]
    have hβ0 : β=0 := by nlinarith [sq_nonneg α,sq_nonneg β]
    have convex := meanConvex v₁ v₂ orthogonal equal (by rw [← hα,hα0]) (by rw [← hβ,hβ0])
    have rhs : 2*M*(α^2+β^2)+2*M*a*r=0 := by rw [ab,← zero]; ring
    linarith
  have rne : r≠0 := positiveR.ne'
  obtain ⟨s,hs⟩ : ∃ s : ℝ,s=1/r := ⟨_,rfl⟩
  have key : s*s*(α^2+β^2)=1 := by rw [← rsq,hs]; field_simp
  have hsr : s*r=1 := by rw [hs]; field_simp
  obtain ⟨p₁,hp₁⟩ : ∃ p : E,p=s•(β•v₁-α•v₂) := ⟨_,rfl⟩
  obtain ⟨p₂,hp₂⟩ : ∃ p : E,p=s•(α•v₁+β•v₂) := ⟨_,rfl⟩
  have np₁ : ⟪n,p₁⟫=0 := by
    rw [hp₁,real_inner_smul_right,inner_sub_right,real_inner_smul_right,real_inner_smul_right,
      ← hα,← hβ]
    ring
  have np₂ : ⟪n,p₂⟫=r := by
    rw [hp₂,real_inner_smul_right,inner_add_right,real_inner_smul_right,real_inner_smul_right,
      ← hα,← hβ]
    calc s*(α*α+β*β)=s*r^2 := by rw [rsq]; ring
      _ = (s*r)*r := by ring
      _ = r := by rw [hsr,one_mul]
  have p12 : ⟪p₁,p₂⟫=0 := by
    rw [hp₁,hp₂]
    simp only [inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,i11,i22,orthogonal,i21]
    ring
  have pp1 : ⟪p₁,p₁⟫=a^2 := by
    rw [hp₁]
    simp only [inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,i11,i22,orthogonal,i21]
    linear_combination a^2*key
  have pp2 : ⟪p₂,p₂⟫=a^2 := by
    rw [hp₂]
    simp only [inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,i11,i22,orthogonal,i21]
    linear_combination a^2*key
  have norm₁ : ‖p₁‖=a := by
    have h := real_inner_self_eq_norm_sq p₁
    rw [pp1] at h
    exact (sq_eq_sq₀ (norm_nonneg p₁) a0).mp h.symm
  have trace : Q p₁ p₁+Q p₂ p₂=Q v₁ v₁+Q v₂ v₂ := by
    rw [hp₁,hp₂]
    simp only [map_smul,map_sub,map_add,_root_.smul_apply,_root_.sub_apply,_root_.add_apply,
      smul_eq_mul]
    linear_combination (Q v₁ v₁+Q v₂ v₂)*key
  obtain ⟨w,hw⟩ : ∃ w : E,w=p₂-r•n := ⟨_,rfl⟩
  have nn : ⟪n,n⟫=1 := by rw [real_inner_self_eq_norm_sq,unit]; ring
  have nw : ⟪n,w⟫=0 := by
    rw [hw,inner_sub_right,real_inner_smul_right,np₂,nn]
    ring
  have p₁w : ⟪p₁,w⟫=0 := by
    rw [hw,inner_sub_right,real_inner_smul_right,p12,real_inner_comm,np₁]
    ring
  have wsq : ‖w‖^2=a^2-r^2 := by
    have np₂' : ⟪p₂,n⟫=r := by rw [real_inner_comm]; exact np₂
    rw [← real_inner_self_eq_norm_sq,hw]
    simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
      pp2,nn,np₂,np₂']
    ring
  have quad₁ := absQuad p₁
  rw [norm₁] at quad₁
  have bound₁ : Q p₁ p₁≤M*a^2 := (le_abs_self _).trans quad₁
  have lower₁ : -(M*a^2)≤Q p₁ p₁ := (neg_le_neg quad₁).trans (neg_abs_le _)
  have tangent : Q p₁ p₁+Q w w≤M*r^2 := by
    by_cases wzero : w=0
    · rw [wzero]
      simp only [map_zero,add_zero]
      have hr2 : a^2=r^2 := by
        have : ‖w‖^2=0 := by rw [wzero,norm_zero]; ring
        linarith
      rw [← hr2]
      exact bound₁
    · have wpos : 0<‖w‖ := norm_pos_iff.mpr wzero
      have apos : 0<a := by
        rcases a0.eq_or_lt with h | h
        · have : ‖w‖^2≤0 := by rw [wsq,← h]; nlinarith [sq_nonneg r]
          nlinarith [wpos]
        · exact h
      obtain ⟨f,hf⟩ : ∃ f : E,f=(a/‖w‖)•w := ⟨_,rfl⟩
      have nf : ⟪n,f⟫=0 := by rw [hf,real_inner_smul_right,nw,mul_zero]
      have p₁f : ⟪p₁,f⟫=0 := by rw [hf,real_inner_smul_right,p₁w,mul_zero]
      have normf : ‖f‖=a := by
        rw [hf,norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg a0 wpos.le),
          div_mul_cancel₀ a wpos.ne']
      have convex := meanConvex p₁ f p₁f (by rw [norm₁,normf]) np₁ nf
      have scale : Q f f=(a/‖w‖)^2*Q w w := by
        rw [hf]
        simp only [map_smul,_root_.smul_apply,smul_eq_mul]
        ring
      have inverse : (‖w‖/a)^2*(a/‖w‖)^2=1 := by
        rw [← mul_pow,div_mul_div_comm,mul_comm ‖w‖ a,
          div_self (mul_ne_zero apos.ne' wpos.ne'),one_pow]
      have wQ : Q w w=(‖w‖/a)^2*Q f f := by
        rw [scale,← mul_assoc,inverse,one_mul]
      have ratio : (‖w‖/a)^2=1-r^2/a^2 := by
        rw [div_pow,wsq,sub_div,div_self (pow_ne_zero 2 apos.ne')]
      have t0 : 0≤1-r^2/a^2 := by rw [← ratio]; positivity
      have hf' : Q f f≤-Q p₁ p₁ := by linarith
      have step : (1-r^2/a^2)*Q f f≤(1-r^2/a^2)*(-Q p₁ p₁) :=
        mul_le_mul_of_nonneg_left hf' t0
      have rr : 0≤r^2/a^2 := by positivity
      have last : r^2/a^2*Q p₁ p₁≤r^2/a^2*(M*a^2) := mul_le_mul_of_nonneg_left bound₁ rr
      have simplify : r^2/a^2*(M*a^2)=M*r^2 := by
        field_simp
      have expand : (1-r^2/a^2)*(-Q p₁ p₁)=-Q p₁ p₁+r^2/a^2*Q p₁ p₁ := by ring
      rw [wQ,ratio]
      linarith
  have decomposition : p₂=r•n+w := by rw [hw]; abel
  have split : Q p₂ p₂=r^2*Q n n+r*(Q n w+Q w n)+Q w w := by
    rw [decomposition]
    simp only [map_add,map_smul,_root_.add_apply,_root_.smul_apply,smul_eq_mul]
    ring
  have normalPart : r^2*Q n n≤M*r^2 := by
    have h := absQuad n
    rw [unit,one_pow,mul_one] at h
    have : Q n n≤M := (le_abs_self _).trans h
    nlinarith [sq_nonneg r]
  have wbound : ‖w‖≤a := by
    have h : ‖w‖^2≤a^2 := by rw [wsq]; nlinarith [sq_nonneg r]
    exact (sq_le_sq₀ (norm_nonneg w) a0).mp h
  have crossPart : r*(Q n w+Q w n)≤2*M*a*r := by
    have h1 := absMixed n w
    have h2 := absMixed w n
    rw [unit,mul_one] at h1
    rw [unit,mul_one] at h2
    have sum : |Q n w+Q w n|≤2*M*a := by
      calc |Q n w+Q w n|≤|Q n w|+|Q w n| := abs_add_le _ _
        _ ≤ M*‖w‖+M*‖w‖ := add_le_add h1 h2
        _ = 2*(M*‖w‖) := by ring
        _ ≤ 2*(M*a) := by gcongr
        _ = 2*M*a := by ring
    calc r*(Q n w+Q w n)≤r*|Q n w+Q w n| := mul_le_mul_of_nonneg_left (le_abs_self _) r0
      _ ≤ r*(2*M*a) := mul_le_mul_of_nonneg_left sum r0
      _ = 2*M*a*r := by ring
  rw [← trace,split,← rsq]
  linarith

/-- The pointwise barrier inequality used in the maximum principle. -/
theorem conformal_barrier_bracket_nonneg (Q : E →L[ℝ] E →L[ℝ] ℝ) (D : E →L[ℝ] ℝ)
    {M c d K : ℝ} (bound : ‖Q‖≤M) (gradientLower : c≤‖D‖) (positiveC : 0<c)
    (positiveD : 0<d) (atMostOne : d≤1)
    (large : 2/d+(2*M+M^2/c^2)/c^2≤K)
    (meanConvex : ∀ w₁ w₂ : E, ⟪w₁,w₂⟫=0 → ‖w₁‖=‖w₂‖ → D w₁=0 → D w₂=0 →
      Q w₁ w₁+Q w₂ w₂≤0)
    {v₁ v₂ : E} (orthogonal : ⟪v₁,v₂⟫=0) (equal : ‖v₁‖=‖v₂‖) :
    0≤-(Q v₁ v₁+Q v₂ v₂)+(‖v₁‖^2+‖v₂‖^2)*‖D‖^2/d+(K-2/d)*((D v₁)^2+(D v₂)^2) := by
  have M0 : 0≤M := (norm_nonneg Q).trans bound
  set g := (toDual ℝ E).symm D
  have gnorm : ‖g‖=‖D‖ := by simp [g]
  have Dpos : 0<‖D‖ := positiveC.trans_le gradientLower
  set n := (1/‖D‖)•g
  have unit : ‖n‖=1 := by
    rw [norm_smul,gnorm,Real.norm_eq_abs,abs_of_pos (by positivity)]
    field_simp
  have Dapply (v : E) : D v=‖D‖*⟪n,v⟫ := by
    rw [real_inner_smul_left,show ⟪g,v⟫=D v from toDual_symm_apply]
    field_simp
  have convexN : ∀ w₁ w₂ : E, ⟪w₁,w₂⟫=0 → ‖w₁‖=‖w₂‖ → ⟪n,w₁⟫=0 → ⟪n,w₂⟫=0 →
      Q w₁ w₁+Q w₂ w₂≤0 := by
    intro w₁ w₂ o e h₁ h₂
    exact meanConvex w₁ w₂ o e (by rw [Dapply,h₁,mul_zero]) (by rw [Dapply,h₂,mul_zero])
  have trace := conformal_pair_trace_bound Q bound unit convexN orthogonal equal
  set r := Real.sqrt (⟪n,v₁⟫^2+⟪n,v₂⟫^2)
  have r0 : 0≤r := Real.sqrt_nonneg _
  have rsq : r^2=⟪n,v₁⟫^2+⟪n,v₂⟫^2 := Real.sq_sqrt (by positivity)
  have normal : (D v₁)^2+(D v₂)^2=‖D‖^2*r^2 := by rw [Dapply,Dapply,rsq]; ring
  set a := ‖v₁‖
  have a0 : 0≤a := norm_nonneg _
  have va : ‖v₂‖=a := equal.symm
  rw [normal,va]
  have Dsq : c^2≤‖D‖^2 := by nlinarith [positiveC.le]
  have dsmall : ‖D‖^2≤‖D‖^2/d := by
    rw [le_div_iff₀ positiveD]
    nlinarith [sq_nonneg ‖D‖]
  have amgm : 2*M*a*r≤a^2*c^2+M^2*r^2/c^2 := by
    have key : 0≤(a*c-M*r/c)^2 := sq_nonneg _
    have expand : (a*c-M*r/c)^2=a^2*c^2-2*M*a*r+M^2*r^2/c^2 := by
      field_simp
      ring
    linarith
  have Kpart : (2*M+M^2/c^2)/c^2*(c^2*r^2)≤(K-2/d)*(‖D‖^2*r^2) := by
    have hK : (2*M+M^2/c^2)/c^2≤K-2/d := by linarith
    have hpos : 0≤(2*M+M^2/c^2)/c^2 := by positivity
    calc (2*M+M^2/c^2)/c^2*(c^2*r^2)≤(K-2/d)*(c^2*r^2) :=
          mul_le_mul_of_nonneg_right hK (by positivity)
      _ ≤ (K-2/d)*(‖D‖^2*r^2) :=
          mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg r]) (hpos.trans hK)
  have simplify : (2*M+M^2/c^2)/c^2*(c^2*r^2)=2*M*r^2+M^2*r^2/c^2 := by
    field_simp
  have trace' : Q v₁ v₁+Q v₂ v₂≤2*M*r^2+2*M*a*r := by
    rw [rsq]
    exact trace
  have h1 : 2*(a^2*c^2)≤(a^2+a^2)*‖D‖^2/d := by
    have : c^2≤‖D‖^2/d := Dsq.trans dsmall
    calc 2*(a^2*c^2)=(a^2+a^2)*c^2 := by ring
      _ ≤ (a^2+a^2)*(‖D‖^2/d) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = (a^2+a^2)*‖D‖^2/d := by ring
  have h2 : 2*M*r^2+M^2*r^2/c^2≤(K-2/d)*(‖D‖^2*r^2) := by
    rw [← simplify]
    exact Kpart
  have h3 : 0≤a^2*c^2 := by positivity
  linarith

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.planeSecondPartial_nonpos_of_isLocalMax
#print axioms TwoAxisHelicoid.planeSecondPartial_comp
#print axioms TwoAxisHelicoid.conformal_pair_trace_bound
#print axioms TwoAxisHelicoid.conformal_barrier_bracket_nonneg
