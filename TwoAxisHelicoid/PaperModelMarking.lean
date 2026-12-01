import TwoAxisHelicoid.PaperStandardStatements
import TwoAxisHelicoid.PaperTheorem15
import TwoAxisHelicoid.CompactPunctureHomeomorphism
import TwoAxisHelicoid.ThetaKernelRegular
import TwoAxisHelicoid.HolomorphicNullImmersion
import TwoAxisHelicoid.ActualTorusManifoldImmersion

/-!
# Theorem 1.5 (`thm:class`)(2): the conformal marking of the scaled model surfaces `κ M₀`
-/

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section

namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Metric Topology Bornology Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-! ### Algebra of the null vector `(-(A+B)/2, i(A-B)/2, h)` with `h² = -AB` -/

/-- `Re p` for `p = (-(A+B)/2, i(A-B)/2, h)`. -/
def uvec (A B h : ℂ) : Fin 3 → ℝ := ![-(A.re + B.re) / 2, -(A.im - B.im) / 2, h.re]

/-- `Re (i p) = -Im p`. -/
def vvec (A B h : ℂ) : Fin 3 → ℝ := ![(A.im + B.im) / 2, -(A.re - B.re) / 2, -h.im]

/-- The value `|Re p|²` of `|w|`. -/
def cval (A B h : ℂ) : ℝ := (normSq A + normSq B) / 4 + normSq h / 2

theorem cross_uv0 (A B h : ℂ) : crossProduct (uvec A B h) (vvec A B h) 0 =
    -(A.im - B.im) / 2 * -h.im - h.re * (-(A.re - B.re) / 2) := by
  simp [crossProduct, uvec, vvec]

theorem cross_uv1 (A B h : ℂ) : crossProduct (uvec A B h) (vvec A B h) 1 =
    h.re * ((A.im + B.im) / 2) - (-(A.re + B.re) / 2) * -h.im := by
  simp [crossProduct, uvec, vvec]

theorem cross_uv2 (A B h : ℂ) : crossProduct (uvec A B h) (vvec A B h) 2 =
    (normSq A - normSq B) / 4 := by
  simp [crossProduct, uvec, vvec, normSq_apply]
  ring

theorem null_re_im {A B h : ℂ} (hE : h ^ 2 = -(A * B)) :
    A.re * B.re - A.im * B.im + h.re ^ 2 - h.im ^ 2 = 0 ∧
      A.re * B.im + A.im * B.re + 2 * h.re * h.im = 0 := by
  have h1 := congrArg Complex.re hE
  have h2 := congrArg Complex.im hE
  simp [sq, Complex.mul_re, Complex.mul_im] at h1 h2
  constructor <;> linarith

theorem cross_uv_normsq {A B h : ℂ} (hE : h ^ 2 = -(A * B)) :
    crossProduct (uvec A B h) (vvec A B h) 0 ^ 2 + crossProduct (uvec A B h) (vvec A B h) 1 ^ 2 +
      crossProduct (uvec A B h) (vvec A B h) 2 ^ 2 = cval A B h ^ 2 := by
  obtain ⟨e1, e2⟩ := null_re_im hE
  rw [cross_uv0, cross_uv1, cross_uv2]
  simp only [cval, normSq_apply]
  linear_combination (-(A.re * B.re - A.im * B.im + h.re ^ 2 - h.im ^ 2) / 4) * e1 +
    (-(A.re * B.im + A.im * B.re + 2 * h.re * h.im) / 4) * e2

theorem cross_uv_gauss {A B h g : ℂ} (h1 : g * h = A) (h2 : h + g * B = 0) :
    crossProduct (uvec A B h) (vvec A B h) 0 = g.re * ((normSq B + normSq h) / 2) ∧
      crossProduct (uvec A B h) (vvec A B h) 1 = g.im * ((normSq B + normSq h) / 2) := by
  have r1 := congrArg Complex.re h1
  have i1 := congrArg Complex.im h1
  have r2 := congrArg Complex.re h2
  have i2 := congrArg Complex.im h2
  simp [Complex.mul_re, Complex.mul_im] at r1 i1 r2 i2
  rw [cross_uv0, cross_uv1]
  simp only [normSq_apply]
  constructor
  · linear_combination (-h.re / 2) * r1 + (-h.im / 2) * i1 + (-B.re / 2) * r2 + (-B.im / 2) * i2
  · linear_combination (h.im / 2) * r1 + (-h.re / 2) * i1 + (B.im / 2) * r2 + (-B.re / 2) * i2

theorem cross_uv_zero_left {A B h : ℂ} (hA : A = 0) (hh : h = 0) :
    crossProduct (uvec A B h) (vvec A B h) 0 = 0 ∧ crossProduct (uvec A B h) (vvec A B h) 1 = 0 := by
  subst hA hh
  rw [cross_uv0, cross_uv1]
  constructor <;> simp

theorem cross_uv_zero_right {A B h : ℂ} (hB : B = 0) (hh : h = 0) :
    crossProduct (uvec A B h) (vvec A B h) 0 = 0 ∧ crossProduct (uvec A B h) (vvec A B h) 1 = 0 := by
  subst hB hh
  rw [cross_uv0, cross_uv1]
  constructor <;> simp

theorem cval_pos {A B h : ℂ} (hAB : A ≠ 0 ∨ B ≠ 0) : 0 < cval A B h := by
  unfold cval
  have hA := normSq_nonneg A
  have hB := normSq_nonneg B
  have hh := normSq_nonneg h
  rcases hAB with hA' | hB'
  · have := normSq_pos.mpr hA'; linarith
  · have := normSq_pos.mpr hB'; linarith

/-! ### The model immersion and its unit normal -/

theorem certifiedPeriodPair_eq :
    certifiedPeriodPair = rhombicPeriodPair t0 certifiedClosedParameters.height_pos := rfl

/-- The model primitive `A₀`, with `X₀ = A₀ - A₀(1)`. -/
abbrev modelA : ℂ → Fin 3 → ℝ :=
  actualGlobalImmersion t0 a0 1 certifiedClosedParameters.height_pos

local notation "modelA_facts" =>
  actual_global_conformal_harmonic_immersion certifiedClosedParameters.height_pos
    certifiedClosedParameters.abscissa_mem one_ne_zero certifiedClosedParameters.vertical_closed
    certifiedClosedParameters.horizontal_closed

/-- `∂_x A₀ × ∂_y A₀`. -/
def modelCross (z : ℂ) : Fin 3 → ℝ := crossProduct (fderiv ℝ modelA z 1) (fderiv ℝ modelA z I)

/-- The unit normal `(∂_x A₀ × ∂_y A₀)/|∂_x A₀ × ∂_y A₀|`. -/
def modelNormal (z : ℂ) : E3 :=
  ‖coordinateToEuclidean (modelCross z)‖⁻¹ • coordinateToEuclidean (modelCross z)

/-- `A = θ_A(z)`, `B = θ_A(-z)`, `h = i(℘(z) - ℘(a₀))`. -/
def kA (z : ℂ) : ℂ := thetaA t0 a0 z
def kB (z : ℂ) : ℂ := thetaA t0 a0 (-z)
def kh (z : ℂ) : ℂ :=
  I * ((rhombicPeriodPair t0 certifiedClosedParameters.height_pos).weierstrassP z -
    (rhombicPeriodPair t0 certifiedClosedParameters.height_pos).weierstrassP a0)

theorem modelA_fderiv {z : ℂ} (hz : z ∉ certifiedPeriodPair.lattice) :
    fderiv ℝ modelA z 1 = uvec (kA z) (kB z) (kh z) ∧
      fderiv ℝ modelA z I = vvec (kA z) (kB z) (kh z) := by
  have hd := ((modelA_facts.2.2.2 z hz).1).fderiv
  rw [hd]
  constructor
  · funext j
    fin_cases j <;> simp [coordinateData, uvec, kA, kB, kh, Complex.mul_re] <;> ring
  · funext j
    fin_cases j <;> simp [coordinateData, vvec, kA, kB, kh, Complex.mul_re, Complex.mul_im] <;> ring

theorem modelCross_eq {z : ℂ} (hz : z ∉ certifiedPeriodPair.lattice) :
    modelCross z = crossProduct (uvec (kA z) (kB z) (kh z)) (vvec (kA z) (kB z) (kh z)) := by
  rw [modelCross, (modelA_fderiv hz).1, (modelA_fderiv hz).2]

theorem a0_not_mem : (a0 : ℂ) ∉ (rhombicPeriodPair t0 certifiedClosedParameters.height_pos).lattice :=
  real_not_mem_rhombic_lattice_of_pos certifiedClosedParameters.height_pos
    certifiedClosedParameters.abscissa_mem.1 (by linarith [certifiedClosedParameters.abscissa_mem.2])

theorem kh_sq {z : ℂ} (hz : z ∉ certifiedPeriodPair.lattice) : kh z ^ 2 = -(kA z * kB z) := by
  have h := thetaA_neg_product certifiedClosedParameters.height_pos a0_not_mem hz
  rw [kA, kB, h, kh]
  ring_nf
  rw [I_sq]
  ring

theorem kAB_ne {z : ℂ} (hz : z ∉ certifiedPeriodPair.lattice) : kA z ≠ 0 ∨ kB z ≠ 0 :=
  thetaA_pair_not_both_zero certifiedClosedParameters.height_pos certifiedClosedParameters.abscissa_mem hz

theorem norm_modelCross {z : ℂ} (hz : z ∉ certifiedPeriodPair.lattice) :
    ‖coordinateToEuclidean (modelCross z)‖ = cval (kA z) (kB z) (kh z) := by
  have hc := cval_pos (h := kh z) (kAB_ne hz)
  have h2 := norm_coord_sq (crossProduct (uvec (kA z) (kB z) (kh z)) (vvec (kA z) (kB z) (kh z)))
  rw [cross_uv_normsq (kh_sq hz)] at h2
  rw [modelCross_eq hz]
  exact (sq_eq_sq₀ (norm_nonneg _) hc.le).mp h2

theorem modelNormal_apply {z : ℂ} (hz : z ∉ certifiedPeriodPair.lattice) (j : Fin 3) :
    WithLp.ofLp (modelNormal z) j = (cval (kA z) (kB z) (kh z))⁻¹ * modelCross z j := by
  simp only [modelNormal, norm_modelCross hz]
  rfl

theorem norm_modelNormal {z : ℂ} (hz : z ∉ certifiedPeriodPair.lattice) : ‖modelNormal z‖ = 1 := by
  have hc := cval_pos (h := kh z) (kAB_ne hz)
  rw [modelNormal, norm_smul, norm_inv, norm_norm, norm_modelCross hz]
  exact inv_mul_cancel₀ hc.ne'

theorem g1_mul_kh {z : ℂ} (hz : z ∉ certifiedPeriodPair.lattice)
    (hzp : z + a0 ∉ certifiedPeriodPair.lattice) : g1 z * kh z = kA z := by
  have h := thetaGauss_height_sigma_of_pos certifiedClosedParameters.height_pos
    certifiedClosedParameters.height_pos 1 a0_not_mem hz hzp
  rw [thetaSigmaKernel_eq_thetaA_of_pos certifiedClosedParameters.height_pos
    certifiedClosedParameters.height_pos z a0_not_mem hz] at h
  simpa [g1, kh, kA] using h

theorem modelNormal_gauss {z : ℂ} (hz : z ∉ certifiedPeriodPair.lattice)
    (hzp : z + a0 ∉ certifiedPeriodPair.lattice) : stereoGauss (modelNormal z) = g1 z := by
  have hc := cval_pos (h := kh z) (kAB_ne hz)
  have hE := kh_sq hz
  simp only [stereoGauss, modelNormal_apply hz, modelCross_eq hz, cross_uv2]
  by_cases hm : z - a0 ∈ certifiedPeriodPair.lattice
  · have hA : kA z = 0 :=
      (thetaA_zero_iff_shift_lattice certifiedClosedParameters.height_pos a0_not_mem hz).mpr hm
    have hh : kh z = 0 := by
      have : kh z ^ 2 = 0 := by rw [hE, hA, zero_mul, neg_zero]
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    obtain ⟨w0, w1⟩ := cross_uv_zero_left hA hh
    have hg : g1 z = 0 := by
      have hs : thetaSigma t0 (z - a0) = 0 :=
        (thetaSigma_zero_iff_lattice_of_pos certifiedClosedParameters.height_pos
          certifiedClosedParameters.height_pos _).mpr hm
      simp [g1, thetaGauss, hs]
    rw [w0, w1, hg]
    simp
  · have hA : kA z ≠ 0 := fun h =>
      hm ((thetaA_zero_iff_shift_lattice certifiedClosedParameters.height_pos a0_not_mem hz).mp h)
    have h1 := g1_mul_kh hz hzp
    have hh : kh z ≠ 0 := by
      intro h; apply hA; rw [← h1, h, mul_zero]
    have h2 : kh z + g1 z * kB z = 0 := by
      apply mul_left_cancel₀ hh
      linear_combination hE + kB z * h1
    obtain ⟨w0, w1⟩ := cross_uv_gauss h1 h2
    have hcw : 0 < (normSq (kB z) + normSq (kh z)) / 2 := by
      have := normSq_pos.mpr hh; have := normSq_nonneg (kB z); linarith
    have hden : (1 : ℂ) - ((cval (kA z) (kB z) (kh z))⁻¹ * ((normSq (kA z) - normSq (kB z)) / 4) : ℝ) =
        (((cval (kA z) (kB z) (kh z))⁻¹ * ((normSq (kB z) + normSq (kh z)) / 2) : ℝ) : ℂ) := by
      rw [← ofReal_one, ← ofReal_sub]
      congr 1
      field_simp
      simp only [cval]
      ring
    rw [w0, w1]
    push_cast at hden ⊢
    rw [hden]
    have hne : ((cval (kA z) (kB z) (kh z) : ℂ))⁻¹ *
        (((normSq (kB z) : ℂ) + (normSq (kh z) : ℂ)) / 2) ≠ 0 := by
      have : (cval (kA z) (kB z) (kh z))⁻¹ * ((normSq (kB z) + normSq (kh z)) / 2) ≠ 0 :=
        mul_ne_zero (inv_ne_zero hc.ne') hcw.ne'
      exact_mod_cast this
    rw [div_eq_iff hne]
    conv_rhs => rw [← Complex.re_add_im (g1 z)]
    ring

theorem modelNormal_pole {z : ℂ} (hz : z ∉ certifiedPeriodPair.lattice)
    (hzp : z + a0 ∈ certifiedPeriodPair.lattice) : modelNormal z = e3 := by
  have hnz : -z ∉ certifiedPeriodPair.lattice := by
    intro h; apply hz; simpa using certifiedPeriodPair.lattice.neg_mem h
  have hB : kB z = 0 := by
    apply (thetaA_zero_iff_shift_lattice certifiedClosedParameters.height_pos a0_not_mem hnz).mpr
    have e : -z - (a0 : ℂ) = -(z + a0) := by ring
    rw [e]
    exact certifiedPeriodPair.lattice.neg_mem hzp
  have hE := kh_sq hz
  have hh : kh z = 0 := by
    have : kh z ^ 2 = 0 := by rw [hE, hB, mul_zero, neg_zero]
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
  have hA : kA z ≠ 0 := by
    rcases kAB_ne hz with h | h
    · exact h
    · exact absurd hB h
  obtain ⟨w0, w1⟩ := cross_uv_zero_right (A := kA z) hB hh
  have hc : cval (kA z) (kB z) (kh z) = (normSq (kA z) - normSq (kB z)) / 4 := by
    simp [cval, hB, hh]
  have hcpos := cval_pos (h := kh z) (kAB_ne hz)
  rw [modelNormal, norm_modelCross hz, e3]
  rw [← map_smul]
  congr 1
  funext j
  rw [modelCross_eq hz]
  fin_cases j <;> simp [cross_uv2, w0, w1, ← hc, hcpos.ne']

/-! ### Continuity of the normal on the torus -/

theorem modelA_periodic (z w : ℂ) (hw : w ∈ certifiedPeriodPair.lattice) :
    modelA (z + w) = modelA z :=
  modelA_facts.1 z w hw

theorem fderiv_modelA_periodic (z w : ℂ) (hw : w ∈ certifiedPeriodPair.lattice) :
    fderiv ℝ modelA (z + w) = fderiv ℝ modelA z := by
  have he : (fun y => modelA (y + w)) = modelA := funext fun y => modelA_periodic y w hw
  rw [← fderiv_comp_add_right, he]

theorem modelNormal_periodic (z w : ℂ) (hw : w ∈ certifiedPeriodPair.lattice) :
    modelNormal (z + w) = modelNormal z := by
  simp only [modelNormal, modelCross, fderiv_modelA_periodic z w hw]

theorem modelNormal_continuousAt {z : ℂ} (hz : z ∉ certifiedPeriodPair.lattice) :
    ContinuousAt modelNormal z := by
  have hfd : ContinuousAt (fderiv ℝ modelA) z := (modelA_facts.2.1 z hz).fderiv.continuousAt
  have hu : ContinuousAt (fun w => fderiv ℝ modelA w 1) z := hfd.clm_apply continuousAt_const
  have hv : ContinuousAt (fun w => fderiv ℝ modelA w I) z := hfd.clm_apply continuousAt_const
  have hcr : ContinuousAt modelCross z := by
    apply continuousAt_pi.2
    intro j
    have hu' (k : Fin 3) : ContinuousAt (fun w => fderiv ℝ modelA w 1 k) z :=
      (continuous_apply k).continuousAt.comp hu
    have hv' (k : Fin 3) : ContinuousAt (fun w => fderiv ℝ modelA w I k) z :=
      (continuous_apply k).continuousAt.comp hv
    fin_cases j <;> simp only [modelCross, cross_apply] <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cons_val_zero, cons_val_one,
        cons_val_two, Nat.succ_eq_add_one, Nat.reduceAdd, head_cons, tail_cons] <;>
      exact ((hu' _).mul (hv' _)).sub ((hu' _).mul (hv' _))
  have hE : ContinuousAt (fun w => coordinateToEuclidean (modelCross w)) z :=
    coordinateToEuclidean.continuous.continuousAt.comp hcr
  have hne : ‖coordinateToEuclidean (modelCross z)‖ ≠ 0 := by
    rw [norm_modelCross hz]; exact (cval_pos (kAB_ne hz)).ne'
  exact (hE.norm.inv₀ hne).smul hE

/-! ### The conformal marking of `κ M₀` -/

theorem model_marking (κ : ℝ) (hκ : κ ≠ 0) : HasModelMarking ((fun x : E3 => κ • x) '' paperM0) := by
  classical
  obtain ⟨-, -, hemb, h1, -, -, hcoord, -⟩ := theorem_1_5_part_1
  set M := (fun x : E3 => κ • x) '' paperM0 with hMdef
  let L := certifiedPeriodPair
  let X : PuncturedPeriodTorus L → E3 := fun q => κ • paperX0 q
  let Xg : ℂ → E3 := fun z => κ • coordinateToEuclidean (X0global z)
  have hX : IsClosedEmbedding X := (Homeomorph.smulOfNeZero κ hκ).isClosedEmbedding.comp hemb
  have hrange : range X = M := by
    rw [hMdef, paperM0, ← range_comp]
    rfl
  let e : PuncturedPeriodTorus L ≃ₜ M := hX.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hrange)
  let nT : PuncturedPeriodTorus L → E3 := fun q => periodTorusLift L modelNormal modelNormal_periodic q.1
  have hnT : Continuous nT := periodTorusLift_continuous_punctured L modelNormal modelNormal_periodic
    (fun z hz => modelNormal_continuousAt hz)
  let N : E3 → E3 := fun x => if hx : x ∈ M then nT (e.symm ⟨x, hx⟩) else 0
  have hNX (q : PuncturedPeriodTorus L) : N (X q) = nT q := by
    have hx : X q ∈ M := hrange ▸ mem_range_self q
    simp only [N, dif_pos hx]
    congr 1
    apply e.symm_apply_eq.mpr
    exact Subtype.ext rfl
  have hXg (z : ℂ) (hz : z ∉ L.lattice) : X (torusPoint z hz) = Xg z := by
    simp only [X, Xg, torusPoint]
    rw [hcoord z hz]
  have hNg (z : ℂ) (hz : z ∉ L.lattice) : N (Xg z) = modelNormal z := by
    rw [← hXg z hz, hNX]
    rfl
  refine ⟨N, Xg, X, ?_, ?_, hX, hrange, hXg, ?_, ?_, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_restrict]
    have hres : M.domRestrict N = nT ∘ e.symm := by
      funext x
      show (if hx : (x : E3) ∈ M then nT (e.symm ⟨x, hx⟩) else 0) = nT (e.symm x)
      rw [dif_pos x.2]
    rw [hres]
    exact hnT.comp e.symm.continuous
  · intro x hx
    rw [← hrange] at hx
    obtain ⟨q, rfl⟩ := hx
    rw [hNX]
    obtain ⟨z, hz⟩ := Quotient.exists_rep q.1
    have hzn : z ∉ L.lattice := fun h =>
      q.2 (by rw [← hz]; exact (periodTorusProjection_eq_zero L z).mpr h)
    have hq : nT q = modelNormal z := by
      simp only [nT]
      rw [← hz]
      rfl
    rw [hq]
    exact norm_modelNormal hzn
  · intro z hz
    obtain ⟨hd0, hinjz, -, hs1, hsI, hs0⟩ := modelA_facts.2.2.2 z hz
    have hd : HasFDerivAt modelA (fderiv ℝ modelA z) z := hd0.differentiableAt.hasFDerivAt
    let D : ℂ →L[ℝ] E3 := κ • (coordinateToEuclidean.comp (fderiv ℝ modelA z))
    have hD : HasFDerivAt Xg D z :=
      (coordinateToEuclidean.hasFDerivAt.comp z (hd.sub_const (modelA 1))).const_smul κ
    have hcpos := cval_pos (h := kh z) (kAB_ne hz)
    have hk2 : 0 < κ ^ 2 := lt_of_le_of_ne (sq_nonneg κ) (Ne.symm (pow_ne_zero 2 hκ))
    refine ⟨D, hD, ?_, ?_, ?_, κ ^ 2 * cval (kA z) (kB z) (kh z), mul_pos hk2 hcpos, ?_⟩
    · simp only [D, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply]
      refine smul_ne_zero hκ ?_
      intro h0
      have h0' : fderiv ℝ modelA z 1 = 0 := by
        have := congrArg WithLp.ofLp h0
        simpa [ofLp_coord] using this
      exact one_ne_zero (hinjz (h0'.trans (map_zero _).symm))
    · simp only [D, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
        real_inner_smul_left, real_inner_smul_right, inner_coord]
      rw [show fderiv ℝ modelA z 1 ⬝ᵥ fderiv ℝ modelA z I = 0 from hs0]
      ring
    · simp only [D, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, norm_smul]
      congr 1
      have hsq : ‖coordinateToEuclidean (fderiv ℝ modelA z 1)‖ ^ 2 =
          ‖coordinateToEuclidean (fderiv ℝ modelA z I)‖ ^ 2 := by
        rw [norm_coord_sq, norm_coord_sq]
        rw [Fin.sum_univ_three] at hs1 hsI
        linarith
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    · rw [hNg z hz, modelNormal, norm_modelCross hz, smul_smul,
        show κ ^ 2 * cval (kA z) (kB z) (kh z) * (cval (kA z) (kB z) (kh z))⁻¹ = κ * κ by
          field_simp]
      simp only [cross3, D, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply]
      rw [show WithLp.ofLp (κ • coordinateToEuclidean (fderiv ℝ modelA z 1)) =
          κ • fderiv ℝ modelA z 1 from rfl,
        show WithLp.ofLp (κ • coordinateToEuclidean (fderiv ℝ modelA z I)) =
          κ • fderiv ℝ modelA z I from rfl]
      simp only [map_smul, LinearMap.smul_apply, smul_smul]
      rfl
  · simp [X, h1]
  · intro z hz
    refine ⟨fun hzp => ?_, fun hzp => ?_⟩
    · rw [hNg z hz]
      exact modelNormal_gauss hz hzp
    · rw [hNg z hz]
      exact modelNormal_pole hz hzp
  · refine ⟨(punctureCompactification (0 : PeriodTorus L)).symm.trans e.onePointCongr, ?_, ?_⟩
    · have h0 : punctureCompactification (0 : PeriodTorus L) OnePoint.infty = 0 := rfl
      rw [Homeomorph.trans_apply, (punctureCompactification (0 : PeriodTorus L)).symm_apply_eq.mpr h0.symm]
      rfl
    · intro q hq
      have hx : punctureCompactification (0 : PeriodTorus L)
          (q : OnePoint {x : PeriodTorus L // x ≠ 0}) = q.1 := rfl
      rw [Homeomorph.trans_apply, (punctureCompactification (0 : PeriodTorus L)).symm_apply_eq.mpr hx.symm]
      rfl

end TwoAxisHelicoid.Paper
