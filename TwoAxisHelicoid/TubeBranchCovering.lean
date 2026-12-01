import TwoAxisHelicoid.TubeBranchNormalForm
import TwoAxisHelicoid.TubeDiskCrossing
import TwoAxisHelicoid.PlaneOrientationJacobian

/-!
Osserman step 1: the projection of a branched minimal disk to its tangent
plane at a branch point is an (m+1)-fold branched covering near the branch
point.

Let `X` be harmonic and weakly conformal with branch-point normal form at `z₀`
(`harmonic_conformal_branch_normal_form`): `Φ = (z-z₀)^m Ψ`, `p = Ψ(z₀)` null and
nonzero.
* The real and imaginary parts of `p` are orthogonal of equal length, so
  `π(x) = (⟪x,Re p⟫ - i⟪x,Im p⟫)/|Re p|²` is a real-linear projection to the
  tangent plane with `π(Re(w p)) = w`.
* The rescaled projection `F = (m+1) π (X - X z₀)` satisfies
  `F(z) = (z-z₀)^{m+1} + O(|z-z₀|^{m+2})` and
  `DF(z) = (m+1)(z-z₀)^m · + O(|z-z₀|^{m+1})`.
Consequences near `z₀`:
* `F` is a local diffeomorphism away from `z₀`;
* on every small circle about `z₀`, `F` winds `m+1` times around every target
  of size below half the circle's image radius;
* every such target is attained in the closed disk, by
  `tube_disk_covers_winding_point`.
This is the local degree `m+1` covering structure used in Osserman's argument.

Reuses `immersionComplexCoefficient_hasFDerivAt`, `nullRealDerivative`,
`coordinateRealPart`, the normal form (TubeBranchNormalForm), the degree theory
(`HasOrientationCircleDegree.family`, `orientationCircle_degree_id/comp`,
`planeOrientationDirection_scaled_ray`) and `tube_disk_covers_winding_point`
(TubeDiskCrossing).
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Metric Filter Topology InnerProductSpace
open scoped Topology

/-- Real and imaginary parts of a null vector are orthogonal and of equal
length. -/
theorem complexNull_real_imag {p : Fin 3 → ℂ} (hp : ComplexNull p) :
    (∑ j,(p j).re*(p j).im)=0 ∧ ∑ j,(p j).re^2=∑ j,(p j).im^2 := by
  unfold ComplexNull at hp
  have hre := congrArg Complex.re hp
  have him := congrArg Complex.im hp
  simp only [Complex.add_re,Complex.add_im,sq,Complex.mul_re,Complex.mul_im,Complex.zero_re,
    Complex.zero_im] at hre him
  simp only [Fin.sum_univ_three,sq]
  constructor <;> linarith

/-- The squared length of the real part of a nonzero null vector is positive. -/
theorem complexNull_real_pos {p : Fin 3 → ℂ} (hp : ComplexNull p) (hne : p≠0) :
    0<∑ j,(p j).re^2 := by
  obtain ⟨_,heq⟩ := complexNull_real_imag hp
  by_contra h
  push Not at h
  have hre : ∀ j,(p j).re=0 := by
    intro j
    have hs := Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ((p i).re)) |>.mp
      (le_antisymm h (Finset.sum_nonneg fun i _ => sq_nonneg _)) j (Finset.mem_univ j)
    exact pow_eq_zero_iff two_ne_zero |>.mp hs
  have him : ∀ j,(p j).im=0 := by
    have h0 : ∑ j,(p j).im^2=0 := by
      rw [← heq]
      exact le_antisymm h (Finset.sum_nonneg fun i _ => sq_nonneg _)
    intro j
    have hs := Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ((p i).im)) |>.mp h0 j
      (Finset.mem_univ j)
    exact pow_eq_zero_iff two_ne_zero |>.mp hs
  exact hne (funext fun j => Complex.ext (hre j) (him j))

/-- The tangent-plane projection of a null vector. -/
noncomputable def nullFrameProjection (p : Fin 3 → ℂ) : (Fin 3 → ℝ) →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => (((∑ j,x j*(p j).re : ℝ) : ℂ)-I*((∑ j,x j*(p j).im : ℝ) : ℂ))/
        ((∑ j,(p j).re^2 : ℝ) : ℂ)
      map_add' := by
        intro x y
        simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]
        push_cast
        ring
      map_smul' := by
        intro c x
        simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_assoc,← Finset.mul_sum]
        rw [Complex.real_smul]
        push_cast
        ring }

theorem nullFrameProjection_apply (p : Fin 3 → ℂ) (x : Fin 3 → ℝ) :
    nullFrameProjection p x=(((∑ j,x j*(p j).re : ℝ) : ℂ)-I*((∑ j,x j*(p j).im : ℝ) : ℂ))/
      ((∑ j,(p j).re^2 : ℝ) : ℂ) := rfl

/-- The projection inverts `w ↦ Re(w p)` for a nonzero null vector `p`. -/
theorem nullFrameProjection_realPart {p : Fin 3 → ℂ} (hp : ComplexNull p) (hne : p≠0) (w : ℂ) :
    nullFrameProjection p (coordinateRealPart (w•p))=w := by
  obtain ⟨orth,eq⟩ := complexNull_real_imag hp
  have pos := complexNull_real_pos hp hne
  rw [nullFrameProjection_apply]
  have h1 : (∑ j,coordinateRealPart (w•p) j*(p j).re)=w.re*∑ j,(p j).re^2 := by
    simp only [coordinateRealPart_apply,Pi.smul_apply,smul_eq_mul,Complex.mul_re,Fin.sum_univ_three]
    simp only [Fin.sum_univ_three] at orth
    linear_combination (-w.im)*orth
  have h2 : (∑ j,coordinateRealPart (w•p) j*(p j).im)=-(w.im*∑ j,(p j).re^2) := by
    simp only [coordinateRealPart_apply,Pi.smul_apply,smul_eq_mul,Complex.mul_re,Fin.sum_univ_three]
    simp only [Fin.sum_univ_three] at orth eq
    linear_combination w.re*orth+w.im*eq
  rw [h1,h2]
  have pos' : ((∑ j,(p j).re^2 : ℝ) : ℂ)≠0 := by exact_mod_cast pos.ne'
  field_simp
  apply Complex.ext <;> simp <;> ring

theorem coordinateRealPart_norm_le (q : Fin 3 → ℂ) : ‖coordinateRealPart q‖≤‖q‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_
  rw [coordinateRealPart_apply,Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans (norm_le_pi_norm q j)

theorem nullRealDerivative_eq_realPart (p : Fin 3 → ℂ) (v : ℂ) :
    nullRealDerivative p v=coordinateRealPart (v•p) := by
  ext j
  simp

/-- **Projected branch normal form.** -/
theorem branch_projection_estimates {X : ℂ → Fin 3 → ℝ} {z₀ : ℂ}
    (harmonic : ∀ᶠ z in 𝓝 z₀,∀ j,HarmonicAt (fun w => X w j) z)
    {m : ℕ} {Ψ : ℂ → Fin 3 → ℂ} (anΨ : AnalyticAt ℂ Ψ z₀) (hne : Ψ z₀≠0)
    (hnull : ComplexNull (Ψ z₀))
    (fac : ∀ᶠ z in 𝓝 z₀,immersionComplexCoefficient X z=(z-z₀)^m•Ψ z) {C : ℝ}
    (rem : ∀ᶠ z in 𝓝 z₀,
      ‖X z-X z₀-coordinateRealPart ((z-z₀)^(m+1)•(((m:ℂ)+1)⁻¹•Ψ z₀))‖≤C*‖z-z₀‖^(m+2)) :
    ∃ C₁ C₂ : ℝ,∀ᶠ z in 𝓝 z₀,
      ‖((m:ℝ)+1)•nullFrameProjection (Ψ z₀) (X z-X z₀)-(z-z₀)^(m+1)‖≤C₁*‖z-z₀‖^(m+2) ∧
      HasFDerivAt (fun w => ((m:ℝ)+1)•nullFrameProjection (Ψ z₀) (X w-X z₀))
        (((m:ℝ)+1)•(nullFrameProjection (Ψ z₀)).comp
          (nullRealDerivative (immersionComplexCoefficient X z))) z ∧
      ∀ v : ℂ,‖(((m:ℝ)+1)•(nullFrameProjection (Ψ z₀)).comp
          (nullRealDerivative (immersionComplexCoefficient X z))) v-((m:ℂ)+1)*(z-z₀)^m*v‖≤
        C₂*‖z-z₀‖^(m+1)*‖v‖ := by
  set π := nullFrameProjection (Ψ z₀) with hπ
  obtain ⟨L,hL⟩ := anΨ.differentiableAt.hasFDerivAt.isBigO_sub.bound
  refine ⟨((m:ℝ)+1)*‖π‖*C,((m:ℝ)+1)*‖π‖*max L 0,?_⟩
  filter_upwards [harmonic,fac,rem,hL] with z harm hf hrem hl
  have m1 : (0:ℝ)≤(m:ℝ)+1 := by positivity
  refine ⟨?_,?_,?_⟩
  · -- the value
    have key : ((m:ℝ)+1)•π (coordinateRealPart ((z-z₀)^(m+1)•(((m:ℂ)+1)⁻¹•Ψ z₀)))=(z-z₀)^(m+1) := by
      rw [smul_smul,nullFrameProjection_realPart hnull hne,Complex.real_smul]
      have : ((m:ℂ)+1)≠0 := by exact_mod_cast Nat.succ_ne_zero m
      push_cast
      field_simp
    have split : ((m:ℝ)+1)•π (X z-X z₀)-(z-z₀)^(m+1)=
        ((m:ℝ)+1)•π (X z-X z₀-coordinateRealPart ((z-z₀)^(m+1)•(((m:ℂ)+1)⁻¹•Ψ z₀))) := by
      have hsub : π (X z-X z₀-coordinateRealPart ((z-z₀)^(m+1)•(((m:ℂ)+1)⁻¹•Ψ z₀)))=
          π (X z-X z₀)-π (coordinateRealPart ((z-z₀)^(m+1)•(((m:ℂ)+1)⁻¹•Ψ z₀))) := map_sub π _ _
      rw [hsub,smul_sub,key]
    rw [split,norm_smul,Real.norm_of_nonneg m1]
    calc ((m:ℝ)+1)*‖π (X z-X z₀-coordinateRealPart ((z-z₀)^(m+1)•(((m:ℂ)+1)⁻¹•Ψ z₀)))‖
        ≤ ((m:ℝ)+1)*(‖π‖*‖X z-X z₀-coordinateRealPart ((z-z₀)^(m+1)•(((m:ℂ)+1)⁻¹•Ψ z₀))‖) :=
          mul_le_mul_of_nonneg_left (π.le_opNorm _) m1
      _ ≤ ((m:ℝ)+1)*(‖π‖*(C*‖z-z₀‖^(m+2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrem (norm_nonneg _)) m1
      _ = ((m:ℝ)+1)*‖π‖*C*‖z-z₀‖^(m+2) := by ring
  · -- the derivative
    have dX : DifferentiableAt ℝ X z :=
      (analyticAt_pi_iff.mpr fun j => _root_.HarmonicAt.analyticAt (harm j)).differentiableAt
    exact ((π.hasFDerivAt.comp z ((immersionComplexCoefficient_hasFDerivAt dX).sub_const (X z₀))).const_smul
      ((m:ℝ)+1))
  · -- the derivative estimate
    intro v
    have expand : (((m:ℝ)+1)•π.comp (nullRealDerivative (immersionComplexCoefficient X z))) v=
        ((m:ℂ)+1)*(z-z₀)^m*v+((m:ℝ)+1)•π (coordinateRealPart ((v*(z-z₀)^m)•(Ψ z-Ψ z₀))) := by
      rw [_root_.smul_apply,ContinuousLinearMap.comp_apply,nullRealDerivative_eq_realPart,hf,
        smul_smul,show v*(z-z₀)^m=v*(z-z₀)^m by rfl]
      have : (v*(z-z₀)^m)•Ψ z=(v*(z-z₀)^m)•Ψ z₀+(v*(z-z₀)^m)•(Ψ z-Ψ z₀) := by
        rw [← smul_add,add_sub_cancel]
      rw [this,map_add,map_add,nullFrameProjection_realPart hnull hne,smul_add,Complex.real_smul]
      push_cast
      ring
    rw [expand,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg m1]
    have b1 : ‖π (coordinateRealPart ((v*(z-z₀)^m)•(Ψ z-Ψ z₀)))‖≤
        ‖π‖*(‖v‖*‖z-z₀‖^m*(max L 0*‖z-z₀‖)) := by
      refine (π.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      refine (coordinateRealPart_norm_le _).trans ?_
      rw [norm_smul,norm_mul,norm_pow]
      exact mul_le_mul_of_nonneg_left (hl.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (norm_nonneg _))) (by positivity)
    calc ((m:ℝ)+1)*‖π (coordinateRealPart ((v*(z-z₀)^m)•(Ψ z-Ψ z₀)))‖
        ≤ ((m:ℝ)+1)*(‖π‖*(‖v‖*‖z-z₀‖^m*(max L 0*‖z-z₀‖))) := mul_le_mul_of_nonneg_left b1 m1
      _ = ((m:ℝ)+1)*‖π‖*max L 0*‖z-z₀‖^(m+1)*‖v‖ := by ring

/-- Points of the projection away from the branch point are regular. -/
theorem branch_projection_regular {m : ℕ} {z₀ z : ℂ} {D : ℂ →L[ℝ] ℂ} {C₂ : ℝ}
    (est : ∀ v : ℂ,‖D v-((m:ℂ)+1)*(z-z₀)^m*v‖≤C₂*‖z-z₀‖^(m+1)*‖v‖)
    (hz : z≠z₀) (small : C₂*‖z-z₀‖<(m:ℝ)+1) : Function.Injective D := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  by_contra hv0
  have e := est v
  rw [hv,zero_sub,norm_neg,norm_mul,norm_mul,norm_pow] at e
  have hn : (0:ℝ)<‖z-z₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  have hm : ‖((m:ℂ)+1)‖=(m:ℝ)+1 := by
    rw [show ((m:ℂ)+1)=(((m:ℝ)+1 : ℝ) : ℂ) by push_cast; ring,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  rw [hm] at e
  have hvp : (0:ℝ)<‖v‖ := norm_pos_iff.mpr hv0
  have hp : (0:ℝ)<‖z-z₀‖^m*‖v‖ := by positivity
  have : ((m:ℝ)+1)*(‖z-z₀‖^m*‖v‖)≤(C₂*‖z-z₀‖)*(‖z-z₀‖^m*‖v‖) := by
    calc ((m:ℝ)+1)*(‖z-z₀‖^m*‖v‖) = (m+1)*‖z-z₀‖^m*‖v‖ := by ring
      _ ≤ C₂*‖z-z₀‖^(m+1)*‖v‖ := e
      _ = (C₂*‖z-z₀‖)*(‖z-z₀‖^m*‖v‖) := by ring
  have := le_of_mul_le_mul_right this hp
  linarith

/-- Quantitative form: the derivative is bounded below by half of the model
`(m+1)|z-z₀|^m`. -/
theorem branch_projection_lower {m : ℕ} {z₀ z : ℂ} {D : ℂ →L[ℝ] ℂ} {C₂ : ℝ}
    (est : ∀ v : ℂ,‖D v-((m:ℂ)+1)*(z-z₀)^m*v‖≤C₂*‖z-z₀‖^(m+1)*‖v‖)
    (small : C₂*‖z-z₀‖≤((m:ℝ)+1)/2) (v : ℂ) :
    ((m:ℝ)+1)/2*‖z-z₀‖^m*‖v‖≤‖D v‖ := by
  have e := est v
  have hm : ‖((m:ℂ)+1)‖=(m:ℝ)+1 := by
    rw [show ((m:ℂ)+1)=(((m:ℝ)+1 : ℝ) : ℂ) by push_cast; ring,Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have h1 : ‖((m:ℂ)+1)*(z-z₀)^m*v‖=((m:ℝ)+1)*(‖z-z₀‖^m*‖v‖) := by
    rw [norm_mul,norm_mul,norm_pow,hm,mul_assoc]
  have h2 : ‖((m:ℂ)+1)*(z-z₀)^m*v‖-‖D v‖≤‖D v-((m:ℂ)+1)*(z-z₀)^m*v‖ := by
    rw [norm_sub_rev]
    exact norm_sub_norm_le _ _
  have hP : (0:ℝ)≤‖z-z₀‖^m*‖v‖ := by positivity
  have h3 : C₂*‖z-z₀‖^(m+1)*‖v‖=(C₂*‖z-z₀‖)*(‖z-z₀‖^m*‖v‖) := by ring
  have h4 : (C₂*‖z-z₀‖)*(‖z-z₀‖^m*‖v‖)≤((m:ℝ)+1)/2*(‖z-z₀‖^m*‖v‖) :=
    mul_le_mul_of_nonneg_right small hP
  have h5 : ((m:ℝ)+1)/2*‖z-z₀‖^m*‖v‖=((m:ℝ)+1)/2*(‖z-z₀‖^m*‖v‖) := by ring
  rw [h1] at h2
  rw [h5]
  linarith

theorem orientationRay_nsmul (n : ℕ) (a : OrientationCircle) :
    orientationRay (n•a)=orientationRay a^n := by
  simp only [orientationRay,orientationCircleHomeomorph,AddCircle.homeomorphCircle_apply,
    AddCircle.toCircle_nsmul,Circle.coe_pow]

theorem orientationCircle_degree_nsmul (n : ℕ) :
    HasOrientationCircleDegree (fun a : OrientationCircle => n•a) n :=
  ⟨fun x => n*x,continuous_const.mul continuous_id,fun x => by
    show (((n:ℝ)*x : ℝ) : OrientationCircle)=n•(x : OrientationCircle)
    rw [show (n:ℝ)*x=n•x by rw [nsmul_eq_mul]]
    exact AddCircle.coe_nsmul (1:ℝ),fun x => by push_cast; ring⟩

/-- A loop staying closer to an `n`-fold round circle about `y` than its radius
has degree `n` about `y`. -/
theorem tube_degree_of_near_multiple_circle {u : OrientationCircle → ℂ} (hu : Continuous u) {y : ℂ}
    {R : ℝ} (hR : 0<R) (n : ℕ) (near : ∀ a,‖u a-y-R•orientationRay (n•a)‖<R) :
    HasOrientationCircleDegree (fun a => planeOrientationDirection (u a-y)) n := by
  let w (t : ℝ × OrientationCircle) :=
    R•orientationRay (n•t.2)+orientationBlend t.1•(u t.2-y-R•orientationRay (n•t.2))
  have cw : Continuous w := by
    have c1 := orientationRay_continuous
    have c2 := orientationBlend_continuous
    have c3 : Continuous fun a : OrientationCircle => n•a := (continuous_id (X := OrientationCircle)).nsmul n
    show Continuous fun t : ℝ × OrientationCircle =>
      R•orientationRay (n•t.2)+orientationBlend t.1•(u t.2-y-R•orientationRay (n•t.2))
    fun_prop
  have nz (t : ℝ × OrientationCircle) : w t≠0 := by
    intro h
    have h1 : ‖R•orientationRay (n•t.2)‖=R := by
      rw [norm_smul,orientationRay_norm,mul_one,Real.norm_of_nonneg hR.le]
    have h2 : ‖orientationBlend t.1•(u t.2-y-R•orientationRay (n•t.2))‖<R := by
      rw [norm_smul,Real.norm_of_nonneg (orientationBlend_mem _).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (orientationBlend_mem _).2).trans_lt (near t.2)
    have h3 := add_eq_zero_iff_eq_neg.mp h
    rw [h3,norm_neg] at h1
    linarith
  have ch : Continuous (fun t => planeOrientationDirection (w t)) :=
    continuous_iff_continuousAt.mpr fun t =>
      (planeOrientationDirection_continuousAt (nz t)).comp cw.continuousAt
  have e0 : ∀ a,w (0,a)=R•orientationRay (n•a) := fun a => by
    simp only [w,orientationBlend_zero,zero_smul,add_zero]
  have e1 : ∀ a,w (1,a)=u a-y := fun a => by
    simp only [w,orientationBlend_one,one_smul]
    abel
  have start : HasOrientationCircleDegree (fun a => planeOrientationDirection (w (0,a))) n := by
    have hid : (fun a => planeOrientationDirection (w (0,a)))=fun a : OrientationCircle => n•a :=
      funext fun a => by rw [e0,planeOrientationDirection_scaled_ray hR]
    rw [hid]
    exact orientationCircle_degree_nsmul n
  have := start.family (t:=1) ch
  simpa only [e1] using this

/-- **Osserman step 1: the branched covering structure of the tangent
projection.** Near a branch point of order `m`, the rescaled tangent projection
`F = (m+1) π (X - X z₀)` satisfies, on a ball of radius `r₀`:
* `|F z| ≥ |z - z₀|^{m+1}/2`, so `z₀` is the only zero;
* away from `z₀`, `F` has injective derivative and is locally injective;
* on each circle of radius `r < r₀`, `F` winds `m+1` times around every target `w`
  with `|w| < r^{m+1}/2`;
* every such target is attained in the closed disk;
* its fibre in the closed disk is finite and lies in the open disk.
Together this is a proper local homeomorphism of degree `m+1` off the centre,
i.e. an `(m+1)`-sheeted branched covering. -/
theorem harmonic_branch_projection_covering {X : ℂ → Fin 3 → ℝ} {z₀ : ℂ}
    (harmonic : ∀ᶠ z in 𝓝 z₀,∀ j,HarmonicAt (fun w => X w j) z)
    (conformal : ∀ᶠ z in 𝓝 z₀,ConformalCoordinateDerivatives X z)
    (nonflat : ¬∀ᶠ z in 𝓝 z₀,immersionComplexCoefficient X z=0) :
    ∃ (m : ℕ) (Ψ : ℂ → Fin 3 → ℂ),AnalyticAt ℂ Ψ z₀ ∧ Ψ z₀≠0 ∧ ComplexNull (Ψ z₀) ∧
      (∀ᶠ z in 𝓝 z₀,immersionComplexCoefficient X z=(z-z₀)^m•Ψ z) ∧
      let F := fun z => ((m:ℝ)+1)•nullFrameProjection (Ψ z₀) (X z-X z₀)
      ∃ r₀>0,(∀ z,‖z-z₀‖<r₀ → ‖z-z₀‖^(m+1)/2≤‖F z‖) ∧
        (∀ z,0<‖z-z₀‖ → ‖z-z₀‖<r₀ →
          Function.Injective (fderiv ℝ F z) ∧ ∀ᶠ y in 𝓝[≠] z,F y≠F z) ∧
        ∀ r,0<r → r<r₀ → ∀ w : ℂ,‖w‖<r^(m+1)/2 →
          HasOrientationCircleDegree
              (fun a => planeOrientationDirection (F (z₀+r•orientationRay a)-w)) (m+1) ∧
            (∃ z∈closedBall z₀ r,F z=w) ∧
            (closedBall z₀ r∩F⁻¹' {w}).Finite ∧
            closedBall z₀ r∩F⁻¹' {w}⊆ball z₀ r := by
  obtain ⟨m,Ψ,anΨ,Ψ0,nullΨ,fac,C,rem⟩ := harmonic_conformal_branch_normal_form harmonic conformal nonflat
  obtain ⟨C₁,C₂,est⟩ := branch_projection_estimates harmonic anΨ Ψ0 nullΨ fac rem
  refine ⟨m,Ψ,anΨ,Ψ0,nullΨ,fac,?_⟩
  intro F
  obtain ⟨δ,δpos,hδ⟩ := Metric.eventually_nhds_iff.mp est
  -- radius choices
  have A₂pos : (0:ℝ)<1/(2*(max C₂ 0+1)) := by
    have : (0:ℝ)≤max C₂ 0 := le_max_right _ _
    positivity
  have A₁pos : (0:ℝ)<1/(2*(max C₁ 0+1)) := by
    have : (0:ℝ)≤max C₁ 0 := le_max_right _ _
    positivity
  obtain ⟨r₀,hδr,hC₂r,hC₁r,r₀pos⟩ : ∃ r₀ : ℝ,r₀≤δ ∧ r₀≤1/(2*(max C₂ 0+1)) ∧
      r₀≤1/(2*(max C₁ 0+1)) ∧ 0<r₀ :=
    ⟨min δ (min (1/(2*(max C₂ 0+1))) (1/(2*(max C₁ 0+1)))),min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _),(min_le_right _ _).trans (min_le_right _ _),
      lt_min δpos (lt_min A₂pos A₁pos)⟩
  have hm1 : (1:ℝ)≤(m:ℝ)+1 := by have := Nat.cast_nonneg (α := ℝ) m; linarith
  have smallC₂ : ∀ z : ℂ,‖z-z₀‖<r₀ → C₂*‖z-z₀‖≤((m:ℝ)+1)/2 := by
    intro z hz
    have h1 : max C₂ 0*‖z-z₀‖≤max C₂ 0*r₀ := mul_le_mul_of_nonneg_left hz.le (le_max_right _ _)
    have h2 : max C₂ 0*r₀≤max C₂ 0*(1/(2*(max C₂ 0+1))) :=
      mul_le_mul_of_nonneg_left hC₂r (le_max_right _ _)
    have h3 : max C₂ 0*(1/(2*(max C₂ 0+1)))<1/2 := by
      rw [mul_one_div,div_lt_iff₀ (by positivity)]
      linarith [le_max_right C₂ 0]
    have h4 : C₂*‖z-z₀‖≤max C₂ 0*‖z-z₀‖ :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    linarith
  have smallC₁ : ∀ z : ℂ,‖z-z₀‖<r₀ → C₁*‖z-z₀‖^(m+2)≤‖z-z₀‖^(m+1)/2 := by
    intro z hz
    have h1 : max C₁ 0*‖z-z₀‖≤max C₁ 0*r₀ := mul_le_mul_of_nonneg_left hz.le (le_max_right _ _)
    have h2 : max C₁ 0*r₀≤max C₁ 0*(1/(2*(max C₁ 0+1))) :=
      mul_le_mul_of_nonneg_left hC₁r (le_max_right _ _)
    have h3 : max C₁ 0*(1/(2*(max C₁ 0+1)))<1/2 := by
      rw [mul_one_div,div_lt_iff₀ (by positivity)]
      linarith [le_max_right C₁ 0]
    have hb : C₁*‖z-z₀‖^(m+2)≤max C₁ 0*‖z-z₀‖^(m+2) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    have hb2 : max C₁ 0*‖z-z₀‖^(m+2)=(max C₁ 0*‖z-z₀‖)*‖z-z₀‖^(m+1) := by ring
    have hp : (0:ℝ)≤‖z-z₀‖^(m+1) := by positivity
    have hb3 : (max C₁ 0*‖z-z₀‖)*‖z-z₀‖^(m+1)≤(1/2)*‖z-z₀‖^(m+1) :=
      mul_le_mul_of_nonneg_right (by linarith) hp
    linarith
  have closeF : ∀ z : ℂ,‖z-z₀‖<r₀ → ‖F z-(z-z₀)^(m+1)‖≤C₁*‖z-z₀‖^(m+2) := fun z hz =>
    (hδ (show dist z z₀<δ by rw [dist_eq_norm]; linarith)).1
  have lowerF : ∀ z : ℂ,‖z-z₀‖<r₀ → ‖z-z₀‖^(m+1)/2≤‖F z‖ := by
    intro z hz
    have h1 := closeF z hz
    have h2 : ‖(z-z₀)^(m+1)‖-‖F z‖≤‖F z-(z-z₀)^(m+1)‖ := by
      rw [norm_sub_rev]
      exact norm_sub_norm_le _ _
    rw [norm_pow] at h2
    have := smallC₁ z hz
    linarith
  have F0 : F z₀=0 := by
    show ((m:ℝ)+1)•nullFrameProjection (Ψ z₀) (X z₀-X z₀)=0
    rw [sub_self,map_zero,smul_zero]
  have locInj : ∀ z : ℂ,0<‖z-z₀‖ → ‖z-z₀‖<r₀ →
      Function.Injective (fderiv ℝ F z) ∧ ∀ᶠ y in 𝓝[≠] z,F y≠F z := by
    intro z hz0 hz
    obtain ⟨_,hd,he⟩ := hδ (show dist z z₀<δ by rw [dist_eq_norm]; linarith)
    have low := fun v => branch_projection_lower he (smallC₂ z hz) v
    have hden : (0:ℝ)<((m:ℝ)+1)*‖z-z₀‖^m := mul_pos (by positivity) (pow_pos hz0 m)
    have hK : (0:ℝ)≤2/(((m:ℝ)+1)*‖z-z₀‖^m) := by positivity
    have anti : AntilipschitzWith ⟨_,hK⟩ (((m:ℝ)+1)•(nullFrameProjection (Ψ z₀)).comp
        (nullRealDerivative (immersionComplexCoefficient X z))) := by
      apply ContinuousLinearMap.antilipschitz_of_bound
      intro v
      show ‖v‖≤2/(((m:ℝ)+1)*‖z-z₀‖^m)*‖(((m:ℝ)+1)•(nullFrameProjection (Ψ z₀)).comp
        (nullRealDerivative (immersionComplexCoefficient X z))) v‖
      have hv := low v
      rw [div_mul_eq_mul_div,le_div_iff₀ hden]
      nlinarith
    refine ⟨?_,?_⟩
    · have hfd : fderiv ℝ F z=_ := hd.fderiv
      rw [hfd]
      exact anti.injective
    · exact hd.eventually_ne ⟨_,anti⟩
  refine ⟨r₀,r₀pos,lowerF,locInj,?_⟩
  intro r rpos hr w hw
  -- the loop is close to the `(m+1)`-fold circle of radius `r^{m+1}`
  have onCircle : ∀ a : OrientationCircle,‖(z₀+r•orientationRay a)-z₀‖=r := fun a => by
    rw [add_sub_cancel_left,norm_smul,orientationRay_norm,mul_one,Real.norm_of_nonneg rpos.le]
  have near : ∀ a,‖F (z₀+r•orientationRay a)-w-(r^(m+1))•orientationRay ((m+1)•a)‖<r^(m+1) := by
    intro a
    have hzr : ‖(z₀+r•orientationRay a)-z₀‖<r₀ := by rw [onCircle]; exact hr
    have hv := closeF _ hzr
    have hs := smallC₁ _ hzr
    have pow : ((z₀+r•orientationRay a)-z₀)^(m+1)=(r^(m+1))•orientationRay ((m+1)•a) := by
      rw [add_sub_cancel_left,orientationRay_nsmul,Complex.real_smul,Complex.real_smul,mul_pow]
      push_cast
      ring
    rw [onCircle] at hv hs
    have e : F (z₀+r•orientationRay a)-w-((z₀+r•orientationRay a)-z₀)^(m+1)=
        (F (z₀+r•orientationRay a)-((z₀+r•orientationRay a)-z₀)^(m+1))-w := by ring
    rw [← pow,e]
    calc ‖(F (z₀+r•orientationRay a)-((z₀+r•orientationRay a)-z₀)^(m+1))-w‖
        ≤ ‖F (z₀+r•orientationRay a)-((z₀+r•orientationRay a)-z₀)^(m+1)‖+‖w‖ := norm_sub_le _ _
      _ < r^(m+1)/2+r^(m+1)/2 := by linarith
      _ = r^(m+1) := by ring
  have contF : ∀ z,dist z z₀<δ → ContinuousAt F z := fun z hz => (hδ hz).2.1.continuousAt
  have contLoop : Continuous fun a : OrientationCircle => F (z₀+r•orientationRay a) := by
    apply continuous_iff_continuousAt.mpr
    intro a
    have h := contF (z₀+r•orientationRay a) (by rw [dist_eq_norm,onCircle]; linarith)
    have c1 := orientationRay_continuous
    exact ContinuousAt.comp (f := fun a : OrientationCircle => z₀+r•orientationRay a) h
      (show Continuous fun a : OrientationCircle => z₀+r•orientationRay a by fun_prop).continuousAt
  have degree := tube_degree_of_near_multiple_circle contLoop (y := w) (pow_pos rpos (m+1)) (m+1) near
  -- the fibre lies in the open disk
  have fibreIn : closedBall z₀ r∩F⁻¹' {w}⊆ball z₀ r := by
    rintro z ⟨hz,hFz⟩
    have hFz' : F z=w := hFz
    rw [mem_closedBall,dist_eq_norm] at hz
    rw [mem_ball,dist_eq_norm]
    by_contra hcon
    have hzr : ‖z-z₀‖=r := le_antisymm hz (not_lt.mp hcon)
    have := lowerF z (by linarith)
    rw [hzr,hFz'] at this
    linarith
  refine ⟨by exact_mod_cast degree,?_,?_,fibreIn⟩
  · -- every small target is attained in the closed disk
    have inBall : ∀ z : closedBall (0:ℂ) 1,dist (z₀+(r:ℂ)*(z:ℂ)) z₀<δ := fun z => by
      have hz := z.2
      rw [mem_closedBall,dist_zero_right] at hz
      rw [dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_of_nonneg rpos.le]
      nlinarith
    let u : C(closedBall (0:ℂ) 1,ℂ) := ⟨fun z => F (z₀+(r:ℂ)*(z:ℂ)),by
      apply continuous_iff_continuousAt.mpr
      intro z
      exact ContinuousAt.comp (f := fun z : closedBall (0:ℂ) 1 => z₀+(r:ℂ)*(z:ℂ)) (contF _ (inBall z))
        (show Continuous fun z : closedBall (0:ℂ) 1 => z₀+(r:ℂ)*(z:ℂ) by fun_prop).continuousAt⟩
    let b : C(OrientationCircle,closedBall (0:ℂ) 1) := ⟨fun a => ⟨orientationRay a,by
      rw [mem_closedBall,dist_zero_right,orientationRay_norm]⟩,
      orientationRay_continuous.subtype_mk (fun a => by
        rw [mem_closedBall,dist_zero_right,orientationRay_norm])⟩
    have deg' : HasOrientationCircleDegree (fun a => planeOrientationDirection (u (b a)-w))
        ((m+1 : ℕ) : ℤ) := by
      have e : (fun a => planeOrientationDirection (u (b a)-w))=
          fun a => planeOrientationDirection (F (z₀+r•orientationRay a)-w) := by
        funext a
        show planeOrientationDirection (F (z₀+(r:ℂ)*orientationRay a)-w)=_
        rw [Complex.real_smul]
      rw [e]
      exact degree
    obtain ⟨z,hz⟩ := tube_disk_covers_winding_point u b (by positivity) deg'
    refine ⟨z₀+(r:ℂ)*(z:ℂ),?_,hz⟩
    have hz1 := z.2
    rw [mem_closedBall,dist_zero_right] at hz1
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg rpos.le]
    nlinarith
  · -- finiteness of the fibre: compact and discrete
    have contOn : ContinuousOn F (closedBall z₀ r) := fun z hz =>
      (contF z (by rw [mem_closedBall] at hz; linarith)).continuousWithinAt
    apply IsCompact.finite
    · exact (isCompact_closedBall z₀ r).of_isClosed_subset
        (contOn.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_singleton)
        inter_subset_left
    · rw [isDiscrete_iff_nhdsNE]
      rintro x ⟨hxB,hxF⟩
      have hxF' : F x=w := hxF
      rw [Filter.inf_principal_eq_bot]
      by_cases hx0 : x=z₀
      · subst hx0
        have hw0 : w=0 := by rw [← hxF',F0]
        filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds x r₀pos),self_mem_nhdsWithin]
          with y hy hy0
        rintro ⟨-,hyF⟩
        have hyF' : F y=w := hyF
        have hpos : 0<‖y-x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy0)
        have := lowerF y (by rw [mem_ball,dist_eq_norm] at hy; exact hy)
        rw [hyF',hw0,norm_zero] at this
        have : 0<‖y-x‖^(m+1)/2 := by positivity
        linarith
      · have hpos : 0<‖x-z₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx0)
        have hlt : ‖x-z₀‖<r₀ := by
          rw [mem_closedBall,dist_eq_norm] at hxB
          linarith
        filter_upwards [(locInj x hpos hlt).2] with y hy
        rintro ⟨-,hyF⟩
        exact hy ((show F y=w from hyF).trans hxF'.symm)

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.complexNull_real_imag
#print axioms TwoAxisHelicoid.nullFrameProjection_realPart
#print axioms TwoAxisHelicoid.branch_projection_estimates
#print axioms TwoAxisHelicoid.branch_projection_regular
#print axioms TwoAxisHelicoid.branch_projection_lower
#print axioms TwoAxisHelicoid.tube_degree_of_near_multiple_circle
#print axioms TwoAxisHelicoid.harmonic_branch_projection_covering
