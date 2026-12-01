import TwoAxisHelicoid.TubeBranchCovering
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
Osserman step 1, completed: the root coordinate of a branched tangent
projection.

`harmonic_branch_projection_covering` (TubeBranchCovering) shows that the
rescaled tangent projection `F = (m+1) π (X - X z₀)` at a branch point of order
`m` is a degree `m+1` branched covering near `z₀`. Here `F` is put in exact normal
form. With
`e(z) = (F z - (z-z₀)^{m+1}) / (z-z₀)^{m+1}` (so `|e(z)| ≤ C|z-z₀|`), set
`ζ(z) = (z-z₀) · exp(log(1+e(z))/(m+1))`.
Then:
* `F = ζ^{m+1}` on a ball, and `ζ(z) = (z-z₀) + O(|z-z₀|²)`;
* `ζ` is `1/2`-close to the identity in the Lipschitz sense (derivative
  estimate plus mean value), hence injective, with
  `closedBall 0 (ε/2) ⊆ ζ(closedBall z₀ ε)`;
* consequently every target `w ≠ 0` with `|w| ≤ (ε/2)^{m+1}` has **exactly**
  `m+1` preimages in `closedBall z₀ ε`.

This is the "(m+1)-to-1 branched covering" form. `ζ` is the topological
(non-holomorphic) Osserman coordinate in which `F` is exactly `ζ ↦ ζ^{m+1}`, so the
sheets over `w` are `ζ⁻¹(λ εᵏ)` with `ε` a primitive `(m+1)`-st root of unity.
This is the input for the double-curve analysis (Osserman step 2).
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Metric Filter Topology InnerProductSpace
open scoped Topology NNReal

/-- The relative error of `F` against the model power `(z-z₀)^(m+1)`. -/
def branchRootError (F : ℂ → ℂ) (z₀ : ℂ) (m : ℕ) (z : ℂ) : ℂ :=
  (F z-(z-z₀)^(m+1))*((z-z₀)^(m+1))⁻¹

/-- The Osserman root coordinate `ζ = (z-z₀)·(1+e)^{1/(m+1)}`. -/
def branchRootCoordinate (F : ℂ → ℂ) (z₀ : ℂ) (m : ℕ) (z : ℂ) : ℂ :=
  (z-z₀)*exp (((m:ℂ)+1)⁻¹*log (1+branchRootError F z₀ m z))

theorem branchRoot_norm_succ (m : ℕ) : ‖((m:ℂ)+1)‖=(m:ℝ)+1 := by
  rw [show ((m:ℂ)+1)=(((m:ℝ)+1 : ℝ) : ℂ) by push_cast; ring,Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]

theorem branchRootError_norm_le {F : ℂ → ℂ} {z₀ z : ℂ} {m : ℕ} {C₁ : ℝ}
    (hE : ‖F z-(z-z₀)^(m+1)‖≤C₁*‖z-z₀‖^(m+2)) :
    ‖branchRootError F z₀ m z‖≤C₁*‖z-z₀‖ := by
  unfold branchRootError
  by_cases hz : z=z₀
  · subst hz
    simp
  · have tpos : 0<‖z-z₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
    rw [norm_mul,norm_inv,norm_pow,mul_inv_le_iff₀ (pow_pos tpos _)]
    calc ‖F z-(z-z₀)^(m+1)‖ ≤ C₁*‖z-z₀‖^(m+2) := hE
      _ = C₁*‖z-z₀‖*‖z-z₀‖^(m+1) := by ring

theorem branchRoot_exp_sub_one_le {m : ℕ} {e : ℂ} (he : ‖e‖≤1/2) :
    ‖exp (((m:ℂ)+1)⁻¹*log (1+e))-1‖≤3*‖e‖ := by
  have hm : ‖((m:ℂ)+1)⁻¹‖≤1 := by
    rw [norm_inv,branchRoot_norm_succ]
    exact inv_le_one_of_one_le₀ (by have := Nat.cast_nonneg (α := ℝ) m; linarith)
  have hl := Complex.norm_log_one_add_half_le_self he
  have hu : ‖((m:ℂ)+1)⁻¹*log (1+e)‖≤3/2*‖e‖ := by
    rw [norm_mul]
    calc ‖((m:ℂ)+1)⁻¹‖*‖log (1+e)‖ ≤ 1*‖log (1+e)‖ :=
          mul_le_mul_of_nonneg_right hm (norm_nonneg _)
      _ ≤ 3/2*‖e‖ := by linarith
  have hu1 : ‖((m:ℂ)+1)⁻¹*log (1+e)‖≤1 := by linarith
  calc ‖exp (((m:ℂ)+1)⁻¹*log (1+e))-1‖ ≤ 2*‖((m:ℂ)+1)⁻¹*log (1+e)‖ :=
        Complex.norm_exp_sub_one_le hu1
    _ ≤ 3*‖e‖ := by linarith

theorem branchRootCoordinate_pow {F : ℂ → ℂ} {z₀ z : ℂ} {m : ℕ} (hz : z≠z₀)
    (he : ‖branchRootError F z₀ m z‖≤1/2) :
    branchRootCoordinate F z₀ m z^(m+1)=F z := by
  have h1 : (1+branchRootError F z₀ m z)≠0 := by
    intro h
    have : branchRootError F z₀ m z=-1 := by linear_combination h
    rw [this,norm_neg,norm_one] at he
    norm_num at he
  have hz' : (z-z₀)^(m+1)≠0 := pow_ne_zero _ (sub_ne_zero.mpr hz)
  have hm : ((m:ℂ)+1)≠0 := by exact_mod_cast Nat.succ_ne_zero m
  unfold branchRootCoordinate
  rw [mul_pow,← Complex.exp_nat_mul]
  have hcancel : ((m+1 : ℕ) : ℂ)*(((m:ℂ)+1)⁻¹*log (1+branchRootError F z₀ m z))=
      log (1+branchRootError F z₀ m z) := by
    push_cast
    field_simp
  rw [hcancel,Complex.exp_log h1]
  unfold branchRootError
  field_simp
  ring

/-- Derivative of the root coordinate away from the centre, with the
`O(|z-z₀|)` estimate against the identity. -/
theorem branchRootCoordinate_hasFDerivAt {F : ℂ → ℂ} {D : ℂ →L[ℝ] ℂ} {z₀ z : ℂ} {m : ℕ}
    {C₁ C₂ : ℝ} (hz : z≠z₀) (hF : HasFDerivAt F D z)
    (hD : ∀ v : ℂ,‖D v-((m:ℂ)+1)*(z-z₀)^m*v‖≤C₂*‖z-z₀‖^(m+1)*‖v‖)
    (hE : ‖F z-(z-z₀)^(m+1)‖≤C₁*‖z-z₀‖^(m+2)) (hsmall : C₁*‖z-z₀‖≤1/2) :
    ∃ D' : ℂ →L[ℝ] ℂ,HasFDerivAt (branchRootCoordinate F z₀ m) D' z ∧
      ∀ v : ℂ,‖D' v-v‖≤(5*(C₂+((m:ℝ)+1)*C₁)+3*C₁)*‖z-z₀‖*‖v‖ := by
  have hz' : z-z₀≠0 := sub_ne_zero.mpr hz
  have tpos : 0<‖z-z₀‖ := norm_pos_iff.mpr hz'
  have t0 : ‖z-z₀‖≠0 := tpos.ne'
  have pz0 : (z-z₀)^(m+1)≠0 := pow_ne_zero _ hz'
  have he : ‖branchRootError F z₀ m z‖≤C₁*‖z-z₀‖ := branchRootError_norm_le hE
  have he2 : ‖branchRootError F z₀ m z‖≤1/2 := he.trans hsmall
  -- the model power
  have hp : HasDerivAt (fun x : ℂ => (x-z₀)^(m+1)) (((m:ℂ)+1)*(z-z₀)^m) z := by
    convert ((hasDerivAt_id' (x := z)).sub_const z₀).fun_pow (m+1) using 1
    simp
  obtain ⟨DE,hDE,hDEv⟩ : ∃ DE : ℂ →L[ℝ] ℂ,HasFDerivAt (fun x => F x-(x-z₀)^(m+1)) DE z ∧
      ∀ v,DE v=D v-v*(((m:ℂ)+1)*(z-z₀)^m) :=
    ⟨_,hF.fun_sub (hp.hasFDerivAt.restrictScalars ℝ),fun v => by simp⟩
  obtain ⟨DP,hDP,hDPv⟩ : ∃ DP : ℂ →L[ℝ] ℂ,HasFDerivAt (fun x : ℂ => ((x-z₀)^(m+1))⁻¹) DP z ∧
      ∀ v,DP v=v*(-(((m:ℂ)+1)*(z-z₀)^m)/((z-z₀)^(m+1))^2) :=
    ⟨_,(hp.inv pz0).hasFDerivAt.restrictScalars ℝ,fun v => by simp⟩
  obtain ⟨De,hDe,hDev⟩ : ∃ De : ℂ →L[ℝ] ℂ,HasFDerivAt (branchRootError F z₀ m) De z ∧
      ∀ v,De v=(F z-(z-z₀)^(m+1))*DP v+((z-z₀)^(m+1))⁻¹*DE v :=
    ⟨_,hDE.fun_mul hDP,fun v => by simp⟩
  have hslit : 1+branchRootError F z₀ m z∈slitPlane := by
    rw [mem_slitPlane_iff]
    left
    have := (abs_le.mp (Complex.abs_re_le_norm (branchRootError F z₀ m z))).1
    rw [Complex.add_re,Complex.one_re]
    linarith
  have hlog := (Complex.hasStrictDerivAt_log hslit).hasDerivAt.comp_hasFDerivAt z (hDe.const_add 1)
  obtain ⟨DL,hDL,hDLv⟩ : ∃ DL : ℂ →L[ℝ] ℂ,
      HasFDerivAt (fun x => log (1+branchRootError F z₀ m x)) DL z ∧
      ∀ v,DL v=(1+branchRootError F z₀ m z)⁻¹*De v :=
    ⟨_,hlog,fun v => by simp⟩
  obtain ⟨Dg,hDg,hDgv⟩ : ∃ Dg : ℂ →L[ℝ] ℂ,
      HasFDerivAt (fun x => exp (((m:ℂ)+1)⁻¹*log (1+branchRootError F z₀ m x))) Dg z ∧
      ∀ v,Dg v=exp (((m:ℂ)+1)⁻¹*log (1+branchRootError F z₀ m z))*(((m:ℂ)+1)⁻¹*DL v) :=
    ⟨_,(hDL.const_mul ((m:ℂ)+1)⁻¹).cexp,fun v => by simp⟩
  obtain ⟨Dz,hDz,hDzv⟩ : ∃ Dz : ℂ →L[ℝ] ℂ,HasFDerivAt (branchRootCoordinate F z₀ m) Dz z ∧
      ∀ v,Dz v=(z-z₀)*Dg v+exp (((m:ℂ)+1)⁻¹*log (1+branchRootError F z₀ m z))*v :=
    ⟨_,((hasFDerivAt_id (𝕜 := ℝ) z).sub_const z₀).fun_mul hDg,fun v => by simp⟩
  refine ⟨Dz,hDz,fun v => ?_⟩
  rw [hDzv,hDgv,hDLv,hDev,hDPv,hDEv]
  -- bounds on the pieces
  have hg1 : ‖exp (((m:ℂ)+1)⁻¹*log (1+branchRootError F z₀ m z))-1‖≤3*(C₁*‖z-z₀‖) :=
    (branchRoot_exp_sub_one_le he2).trans (by linarith)
  have hg : ‖exp (((m:ℂ)+1)⁻¹*log (1+branchRootError F z₀ m z))‖≤5/2 := by
    have h := norm_add_le (exp (((m:ℂ)+1)⁻¹*log (1+branchRootError F z₀ m z))-1) 1
    rw [sub_add_cancel,norm_one] at h
    linarith
  have hc : ‖((m:ℂ)+1)⁻¹‖≤1 := by
    rw [norm_inv,branchRoot_norm_succ]
    exact inv_le_one_of_one_le₀ (by have := Nat.cast_nonneg (α := ℝ) m; linarith)
  have hinv : ‖(1+branchRootError F z₀ m z)⁻¹‖≤2 := by
    have h := norm_add_le (1+branchRootError F z₀ m z) (-branchRootError F z₀ m z)
    rw [add_neg_cancel_right,norm_one,norm_neg] at h
    rw [norm_inv]
    exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
  have hpz : ‖(z-z₀)^(m+1)‖=‖z-z₀‖^(m+1) := norm_pow _ _
  have hp' : ‖((m:ℂ)+1)*(z-z₀)^m‖=((m:ℝ)+1)*‖z-z₀‖^m := by
    rw [norm_mul,norm_pow,branchRoot_norm_succ]
  have hA : ‖(F z-(z-z₀)^(m+1))*(v*(-(((m:ℂ)+1)*(z-z₀)^m)/((z-z₀)^(m+1))^2))‖≤
      ((m:ℝ)+1)*C₁*‖v‖ := by
    rw [norm_mul,norm_mul,norm_div,norm_neg,norm_pow,hp',hpz]
    calc ‖F z-(z-z₀)^(m+1)‖*(‖v‖*(((m:ℝ)+1)*‖z-z₀‖^m/(‖z-z₀‖^(m+1))^2))
        ≤ C₁*‖z-z₀‖^(m+2)*(‖v‖*(((m:ℝ)+1)*‖z-z₀‖^m/(‖z-z₀‖^(m+1))^2)) :=
          mul_le_mul_of_nonneg_right hE (by positivity)
      _ = ((m:ℝ)+1)*C₁*‖v‖ := by
          field_simp
          ring
  have hB : ‖((z-z₀)^(m+1))⁻¹*(D v-v*(((m:ℂ)+1)*(z-z₀)^m))‖≤C₂*‖v‖ := by
    have h1 : ‖D v-v*(((m:ℂ)+1)*(z-z₀)^m)‖≤C₂*‖z-z₀‖^(m+1)*‖v‖ := by
      rw [mul_comm v]
      exact hD v
    rw [norm_mul,norm_inv,hpz]
    calc (‖z-z₀‖^(m+1))⁻¹*‖D v-v*(((m:ℂ)+1)*(z-z₀)^m)‖
        ≤ (‖z-z₀‖^(m+1))⁻¹*(C₂*‖z-z₀‖^(m+1)*‖v‖) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = C₂*‖v‖ := by
          field_simp
  -- assemble
  set g := exp (((m:ℂ)+1)⁻¹*log (1+branchRootError F z₀ m z)) with hg_def
  set c := ((m:ℂ)+1)⁻¹ with hc_def
  set A := (F z-(z-z₀)^(m+1))*(v*(-(((m:ℂ)+1)*(z-z₀)^m)/((z-z₀)^(m+1))^2)) with hA_def
  set B := ((z-z₀)^(m+1))⁻¹*(D v-v*(((m:ℂ)+1)*(z-z₀)^m)) with hB_def
  set q := (1+branchRootError F z₀ m z)⁻¹ with hq_def
  have split : (z-z₀)*(g*(c*(q*(A+B))))+g*v-v=(z-z₀)*g*c*q*(A+B)+(g-1)*v := by ring
  rw [split]
  calc ‖(z-z₀)*g*c*q*(A+B)+(g-1)*v‖ ≤ ‖(z-z₀)*g*c*q*(A+B)‖+‖(g-1)*v‖ := norm_add_le _ _
    _ ≤ ‖z-z₀‖*‖g‖*‖c‖*‖q‖*(‖A‖+‖B‖)+‖g-1‖*‖v‖ := by
        rw [norm_mul,norm_mul,norm_mul,norm_mul,norm_mul (g-1)]
        gcongr
        exact norm_add_le _ _
    _ ≤ ‖z-z₀‖*(5/2)*1*2*(((m:ℝ)+1)*C₁*‖v‖+C₂*‖v‖)+3*(C₁*‖z-z₀‖)*‖v‖ := by
        gcongr
    _ = (5*(C₂+((m:ℝ)+1)*C₁)+3*C₁)*‖z-z₀‖*‖v‖ := by ring

/-- Counting preimages through a root coordinate. -/
theorem branch_root_fibre_card {ζ F : ℂ → ℂ} {z₀ : ℂ} {m : ℕ} {ε : ℝ} (hε : 0≤ε)
    (hpow : ∀ z∈closedBall z₀ ε,F z=ζ z^(m+1)) (hinj : InjOn ζ (closedBall z₀ ε))
    (hsurj : closedBall 0 (ε/2)⊆ζ '' closedBall z₀ ε) {w : ℂ} (hw0 : w≠0)
    (hw : ‖w‖≤(ε/2)^(m+1)) : (closedBall z₀ ε∩F⁻¹' {w}).ncard=m+1 := by
  classical
  have hm : 0<m+1 := Nat.succ_pos m
  have himg : ζ '' (closedBall z₀ ε∩F⁻¹' {w})=
      ((Polynomial.nthRootsFinset (m+1) w : Finset ℂ) : Set ℂ) := by
    ext l
    rw [Finset.mem_coe,Polynomial.mem_nthRootsFinset hm]
    constructor
    · rintro ⟨z,⟨hz,hFz⟩,rfl⟩
      rw [← hpow z hz]
      exact hFz
    · intro hl
      have hnorm : ‖l‖≤ε/2 := by
        have h1 : ‖l‖^(m+1)≤(ε/2)^(m+1) := by
          rw [← norm_pow,hl]
          exact hw
        exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by linarith) (Nat.succ_ne_zero m)).mp h1
      obtain ⟨z,hz,rfl⟩ := hsurj (mem_closedBall_zero_iff.mpr hnorm)
      refine ⟨z,⟨hz,?_⟩,rfl⟩
      show F z=w
      rw [hpow z hz,hl]
  rw [← (hinj.mono inter_subset_left).ncard_image,himg,Set.ncard_coe_finset]
  have hprim := Complex.isPrimitiveRoot_exp (m+1) (Nat.succ_ne_zero m)
  obtain ⟨α,hα⟩ := IsAlgClosed.exists_pow_nat_eq w hm
  rw [Polynomial.nthRootsFinset_def,Multiset.toFinset_card_of_nodup (hprim.nthRoots_nodup hw0),
    hprim.card_nthRoots,ite_eq_left ⟨α,hα⟩]

/-- **Root coordinate from the branch estimates.** -/
theorem branch_root_of_estimates {F : ℂ → ℂ} {D : ℂ → ℂ →L[ℝ] ℂ} {z₀ : ℂ} {m : ℕ} {C₁ C₂ : ℝ}
    (est : ∀ᶠ z in 𝓝 z₀,‖F z-(z-z₀)^(m+1)‖≤C₁*‖z-z₀‖^(m+2) ∧ HasFDerivAt F (D z) z ∧
      ∀ v : ℂ,‖D z v-((m:ℂ)+1)*(z-z₀)^m*v‖≤C₂*‖z-z₀‖^(m+1)*‖v‖) :
    ∃ ρ>0,∃ K : ℝ,0≤K ∧ branchRootCoordinate F z₀ m z₀=0 ∧
      (∀ z∈ball z₀ ρ,F z=branchRootCoordinate F z₀ m z^(m+1)) ∧
      (∀ z∈ball z₀ ρ,‖branchRootCoordinate F z₀ m z-(z-z₀)‖≤K*‖z-z₀‖^2) ∧
      ApproximatesLinearOn (branchRootCoordinate F z₀ m) (ContinuousLinearMap.id ℝ ℂ)
        (ball z₀ ρ) (1/2 : ℝ≥0) ∧
      InjOn (branchRootCoordinate F z₀ m) (ball z₀ ρ) ∧
      (∀ ε,0≤ε → ε<ρ → closedBall 0 (ε/2)⊆branchRootCoordinate F z₀ m '' closedBall z₀ ε) ∧
      ∀ ε,0≤ε → ε<ρ → ∀ w : ℂ,w≠0 → ‖w‖≤(ε/2)^(m+1) →
        (closedBall z₀ ε∩F⁻¹' {w}).ncard=m+1 := by
  obtain ⟨δ,δpos,hδ⟩ := Metric.eventually_nhds_iff.mp est
  obtain ⟨A,A0,hAC⟩ : ∃ A : ℝ,0≤A ∧ C₁≤A := ⟨max C₁ 0,le_max_right _ _,le_max_left _ _⟩
  obtain ⟨B,B0,hBC⟩ : ∃ B : ℝ,0≤B ∧ C₂≤B := ⟨max C₂ 0,le_max_right _ _,le_max_left _ _⟩
  have K0 : 0≤5*(B+((m:ℝ)+1)*A)+3*A := by positivity
  obtain ⟨ρ,hρδ,hρA,hρK,ρpos⟩ : ∃ ρ : ℝ,ρ≤δ ∧ A*ρ≤1/2 ∧ (5*(B+((m:ℝ)+1)*A)+3*A)*ρ≤1/2 ∧ 0<ρ := by
    refine ⟨min δ (min (1/(2*(A+1))) (1/(2*((5*(B+((m:ℝ)+1)*A)+3*A)+1)))),min_le_left _ _,?_,?_,?_⟩
    · calc A*min δ (min (1/(2*(A+1))) (1/(2*((5*(B+((m:ℝ)+1)*A)+3*A)+1))))
          ≤ A*(1/(2*(A+1))) :=
            mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) A0
        _ ≤ 1/2 := by
            rw [mul_one_div,div_le_iff₀ (by positivity)]
            linarith
    · calc (5*(B+((m:ℝ)+1)*A)+3*A)*min δ (min (1/(2*(A+1))) (1/(2*((5*(B+((m:ℝ)+1)*A)+3*A)+1))))
          ≤ (5*(B+((m:ℝ)+1)*A)+3*A)*(1/(2*((5*(B+((m:ℝ)+1)*A)+3*A)+1))) :=
            mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) K0
        _ ≤ 1/2 := by
            rw [mul_one_div,div_le_iff₀ (by positivity)]
            linarith
    · exact lt_min δpos (lt_min (by positivity) (by positivity))
  have inB : ∀ z∈ball z₀ ρ,dist z z₀<δ := fun z hz => lt_of_lt_of_le hz hρδ
  have nB : ∀ z∈ball z₀ ρ,‖z-z₀‖<ρ := fun z hz => by rwa [mem_ball,dist_eq_norm] at hz
  have hE : ∀ z∈ball z₀ ρ,‖F z-(z-z₀)^(m+1)‖≤A*‖z-z₀‖^(m+2) := fun z hz =>
    ((hδ (inB z hz)).1).trans (mul_le_mul_of_nonneg_right hAC (by positivity))
  have hDb : ∀ z∈ball z₀ ρ,∀ v : ℂ,‖D z v-((m:ℂ)+1)*(z-z₀)^m*v‖≤B*‖z-z₀‖^(m+1)*‖v‖ :=
    fun z hz v => ((hδ (inB z hz)).2.2 v).trans (by gcongr)
  have hsmall : ∀ z∈ball z₀ ρ,A*‖z-z₀‖≤1/2 := fun z hz =>
    (mul_le_mul_of_nonneg_left (nB z hz).le A0).trans hρA
  have he : ∀ z∈ball z₀ ρ,‖branchRootError F z₀ m z‖≤A*‖z-z₀‖ := fun z hz =>
    branchRootError_norm_le (hE z hz)
  have he2 : ∀ z∈ball z₀ ρ,‖branchRootError F z₀ m z‖≤1/2 := fun z hz =>
    (he z hz).trans (hsmall z hz)
  have F0 : F z₀=0 := by simpa using hE z₀ (mem_ball_self ρpos)
  have ζ0 : branchRootCoordinate F z₀ m z₀=0 := by simp [branchRootCoordinate]
  have hpow : ∀ z∈ball z₀ ρ,F z=branchRootCoordinate F z₀ m z^(m+1) := by
    intro z hz
    by_cases hz0 : z=z₀
    · subst hz0
      rw [ζ0,F0,zero_pow (Nat.succ_ne_zero m)]
    · exact (branchRootCoordinate_pow hz0 (he2 z hz)).symm
  have quad : ∀ z∈ball z₀ ρ,‖branchRootCoordinate F z₀ m z-(z-z₀)‖≤3*A*‖z-z₀‖^2 := by
    intro z hz
    have hg1 : ‖exp (((m:ℂ)+1)⁻¹*log (1+branchRootError F z₀ m z))-1‖≤3*(A*‖z-z₀‖) :=
      (branchRoot_exp_sub_one_le (he2 z hz)).trans (by linarith [he z hz])
    have hsplit : branchRootCoordinate F z₀ m z-(z-z₀)=
        (z-z₀)*(exp (((m:ℂ)+1)⁻¹*log (1+branchRootError F z₀ m z))-1) := by
      unfold branchRootCoordinate
      ring
    rw [hsplit,norm_mul]
    calc ‖z-z₀‖*‖exp (((m:ℂ)+1)⁻¹*log (1+branchRootError F z₀ m z))-1‖
        ≤ ‖z-z₀‖*(3*(A*‖z-z₀‖)) := mul_le_mul_of_nonneg_left hg1 (norm_nonneg _)
      _ = 3*A*‖z-z₀‖^2 := by ring
  -- derivative at the centre
  have hd0 : HasFDerivAt (branchRootCoordinate F z₀ m) (ContinuousLinearMap.id ℝ ℂ) z₀ := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.isLittleO_iff.mpr fun c hc => ?_
    have hr : 0<min ρ (c/(3*A+1)) := lt_min ρpos (by positivity)
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) hr] with h hh
    rw [mem_ball,dist_zero_right] at hh
    have hhρ : z₀+h∈ball z₀ ρ := by
      rw [mem_ball,dist_eq_norm,add_sub_cancel_left]
      exact hh.trans_le (min_le_left _ _)
    have hq := quad (z₀+h) hhρ
    rw [add_sub_cancel_left] at hq
    rw [ζ0,sub_zero,ContinuousLinearMap.id_apply]
    have h1 : 3*A*‖h‖≤c := by
      have h2 : ‖h‖≤c/(3*A+1) := (hh.trans_le (min_le_right _ _)).le
      have h3 : (3*A)*‖h‖≤(3*A+1)*‖h‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      have h4 : (3*A+1)*‖h‖≤c := by
        rw [le_div_iff₀ (by positivity)] at h2
        linarith
      linarith
    calc ‖branchRootCoordinate F z₀ m (z₀+h)-h‖ ≤ 3*A*‖h‖^2 := hq
      _ = (3*A*‖h‖)*‖h‖ := by ring
      _ ≤ c*‖h‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  have deriv : ∀ z∈ball z₀ ρ,∃ D' : ℂ →L[ℝ] ℂ,HasFDerivAt (branchRootCoordinate F z₀ m) D' z ∧
      ‖D'-ContinuousLinearMap.id ℝ ℂ‖≤1/2 := by
    intro z hz
    by_cases hz0 : z=z₀
    · subst hz0
      exact ⟨_,hd0,by simp⟩
    · obtain ⟨D',hD',hb⟩ := branchRootCoordinate_hasFDerivAt hz0 (hδ (inB z hz)).2.1
        (hDb z hz) (hE z hz) (hsmall z hz)
      refine ⟨D',hD',ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_⟩
      show ‖D' v-v‖≤1/2*‖v‖
      have hK : (5*(B+((m:ℝ)+1)*A)+3*A)*‖z-z₀‖≤1/2 :=
        (mul_le_mul_of_nonneg_left (nB z hz).le K0).trans hρK
      exact (hb v).trans (mul_le_mul_of_nonneg_right hK (norm_nonneg v))
  -- mean value: approximation by the identity
  have approx : ApproximatesLinearOn (branchRootCoordinate F z₀ m) (ContinuousLinearMap.id ℝ ℂ)
      (ball z₀ ρ) (1/2 : ℝ≥0) := by
    show ∀ x∈ball z₀ ρ,∀ y∈ball z₀ ρ,_
    intro x hx y hy
    have hf : ∀ z∈ball z₀ ρ,HasFDerivWithinAt (branchRootCoordinate F z₀ m)
        (fderiv ℝ (branchRootCoordinate F z₀ m) z) (ball z₀ ρ) z := fun z hz => by
      obtain ⟨D',hD',_⟩ := deriv z hz
      rw [hD'.fderiv]
      exact hD'.hasFDerivWithinAt
    have bound : ∀ z∈ball z₀ ρ,
        ‖fderiv ℝ (branchRootCoordinate F z₀ m) z-ContinuousLinearMap.id ℝ ℂ‖≤1/2 := fun z hz => by
      obtain ⟨D',hD',hb⟩ := deriv z hz
      rw [hD'.fderiv]
      exact hb
    have half : ((1/2 : ℝ≥0) : ℝ)=1/2 := by rw [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
    rw [half]
    exact (convex_ball z₀ ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le' hf bound hy hx
  have approx' : ApproximatesLinearOn (branchRootCoordinate F z₀ m)
      ((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) (ball z₀ ρ) (1/2 : ℝ≥0) := by
    rw [ContinuousLinearEquiv.coe_refl]
    exact approx
  have hN : ‖(((ContinuousLinearEquiv.refl ℝ ℂ).symm : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ)‖₊=1 := by
    rw [ContinuousLinearEquiv.refl_symm,ContinuousLinearEquiv.coe_refl,ContinuousLinearMap.nnnorm_id]
  have hc : Subsingleton ℂ ∨ (1/2 : ℝ≥0)<
      ‖(((ContinuousLinearEquiv.refl ℝ ℂ).symm : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ)‖₊⁻¹ := by
    right
    rw [hN,inv_one]
    norm_num
  have inj : InjOn (branchRootCoordinate F z₀ m) (ball z₀ ρ) := approx'.injOn hc
  have surj : ∀ ε,0≤ε → ε<ρ → closedBall 0 (ε/2)⊆branchRootCoordinate F z₀ m '' closedBall z₀ ε := by
    intro ε ε0 ερ
    have hsub : closedBall z₀ ε⊆ball z₀ ρ := closedBall_subset_ball ερ
    have hS := approx'.surjOn_closedBall_of_nonlinearRightInverse
      (ContinuousLinearEquiv.refl ℝ ℂ).toNonlinearRightInverse ε0 hsub
    have hn : (((ContinuousLinearEquiv.refl ℝ ℂ).toNonlinearRightInverse.nnnorm : ℝ≥0) : ℝ)=1 := by
      show ((‖(((ContinuousLinearEquiv.refl ℝ ℂ).symm : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ)‖₊ : ℝ≥0) : ℝ)=1
      rw [hN]
      rfl
    rw [hn,ζ0] at hS
    intro x hx
    apply hS
    rw [mem_closedBall] at hx ⊢
    have hrad : ((1:ℝ)⁻¹-((1/2 : ℝ≥0) : ℝ))*ε=ε/2 := by
      rw [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
      ring
    exact hx.trans (le_of_eq hrad.symm)
  have card : ∀ ε,0≤ε → ε<ρ → ∀ w : ℂ,w≠0 → ‖w‖≤(ε/2)^(m+1) →
      (closedBall z₀ ε∩F⁻¹' {w}).ncard=m+1 :=
    fun ε ε0 ερ w hw0 hw => branch_root_fibre_card ε0
      (fun z hz => hpow z (closedBall_subset_ball ερ hz)) (inj.mono (closedBall_subset_ball ερ))
      (surj ε ε0 ερ) hw0 hw
  exact ⟨ρ,ρpos,3*A,by positivity,ζ0,hpow,quad,approx,inj,surj,card⟩

/-- **Osserman step 1 in root form.** Near a branch point of order `m`, the
rescaled tangent projection is exactly `ζ^{m+1}` for a coordinate `ζ` that is
`1/2`-Lipschitz-close to the identity and `O(|z-z₀|²)`-close to `z-z₀`, hence
injective and onto a ball. Every small nonzero target therefore has exactly
`m+1` preimages: an `(m+1)`-to-`1` branched covering. -/
theorem harmonic_branch_projection_root {X : ℂ → Fin 3 → ℝ} {z₀ : ℂ}
    (harmonic : ∀ᶠ z in 𝓝 z₀,∀ j,HarmonicAt (fun w => X w j) z)
    (conformal : ∀ᶠ z in 𝓝 z₀,ConformalCoordinateDerivatives X z)
    (nonflat : ¬∀ᶠ z in 𝓝 z₀,immersionComplexCoefficient X z=0) :
    ∃ (m : ℕ) (Ψ : ℂ → Fin 3 → ℂ),AnalyticAt ℂ Ψ z₀ ∧ Ψ z₀≠0 ∧ ComplexNull (Ψ z₀) ∧
      (∀ᶠ z in 𝓝 z₀,immersionComplexCoefficient X z=(z-z₀)^m•Ψ z) ∧
      let F := fun z => ((m:ℝ)+1)•nullFrameProjection (Ψ z₀) (X z-X z₀)
      ∃ ρ>0,∃ (ζ : ℂ → ℂ) (K : ℝ),0≤K ∧ ζ z₀=0 ∧
        (∀ z∈ball z₀ ρ,F z=ζ z^(m+1)) ∧
        (∀ z∈ball z₀ ρ,‖ζ z-(z-z₀)‖≤K*‖z-z₀‖^2) ∧
        ApproximatesLinearOn ζ (ContinuousLinearMap.id ℝ ℂ) (ball z₀ ρ) (1/2 : ℝ≥0) ∧
        InjOn ζ (ball z₀ ρ) ∧
        (∀ ε,0≤ε → ε<ρ → closedBall 0 (ε/2)⊆ζ '' closedBall z₀ ε) ∧
        ∀ ε,0≤ε → ε<ρ → ∀ w : ℂ,w≠0 → ‖w‖≤(ε/2)^(m+1) →
          (closedBall z₀ ε∩F⁻¹' {w}).ncard=m+1 := by
  obtain ⟨m,Ψ,anΨ,Ψ0,nullΨ,fac,C,rem⟩ := harmonic_conformal_branch_normal_form harmonic conformal nonflat
  obtain ⟨C₁,C₂,est⟩ := branch_projection_estimates harmonic anΨ Ψ0 nullΨ fac rem
  refine ⟨m,Ψ,anΨ,Ψ0,nullΨ,fac,?_⟩
  intro F
  obtain ⟨ρ,ρpos,K,K0,h0,hpow,quad,approx,inj,surj,card⟩ :=
    branch_root_of_estimates (F := F)
      (D := fun z => ((m:ℝ)+1)•(nullFrameProjection (Ψ z₀)).comp
        (nullRealDerivative (immersionComplexCoefficient X z))) est
  exact ⟨ρ,ρpos,_,K,K0,h0,hpow,quad,approx,inj,surj,card⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.branchRootError_norm_le
#print axioms TwoAxisHelicoid.branchRoot_exp_sub_one_le
#print axioms TwoAxisHelicoid.branchRootCoordinate_pow
#print axioms TwoAxisHelicoid.branchRootCoordinate_hasFDerivAt
#print axioms TwoAxisHelicoid.branch_root_fibre_card
#print axioms TwoAxisHelicoid.branch_root_of_estimates
#print axioms TwoAxisHelicoid.harmonic_branch_projection_root
