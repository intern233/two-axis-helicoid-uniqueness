import TwoAxisHelicoid.HarmonicComplexCoefficient
import TwoAxisHelicoid.ParameterDiskMinPrinciple
import TwoAxisHelicoid.ProvedPlanarSchoenflies
import TwoAxisHelicoid.NormalPlaneComplexCoordinates
import TwoAxisHelicoid.PlaneOrientationRay
import Mathlib.Analysis.Complex.OpenMapping

/-!
# Planar interior avoidance for conformal harmonic disks

When a nonconstant harmonic weakly conformal map `X : D̄ → ℝ³` lies in an affine plane
`{y | ⟪n₀, y⟫ = a₀}` and maps the unit circle onto a planar Jordan curve `γ`, the open disk
cannot touch `γ`:

* `tube_ti_false_branch_holomorphic_or_antiholomorphic`: a harmonic weakly conformal map
  `F : D → ℂ` is either holomorphic (`AnalyticOnNhd ℂ F (ball 0 1)`) or antiholomorphic
  (`AnalyticOnNhd ℂ (conj ∘ F) (ball 0 1)`). The two Wirtinger combinations
  `U ± I * V` of the holomorphic coefficients of `Re F` and `Im F` multiply to `U² + V² = 0`
  by conformality, so one vanishes identically on the connected disk.
* `tube_ti_false_branch_plane_isOpen_image`: if `F` is nonconstant, `F '' ball 0 1` is open
  by the complex open mapping theorem (`AnalyticOnNhd.is_constant_or_isOpen`).
* `tube_ti_false_branch_open_image_avoids_jordan`: a continuous disk map `F` with open
  interior image `U` and `F(∂D) ⊆ C` (a Jordan curve) avoids `C` on `ball 0 1`. Indeed,
  `outside C ⊆ (F '' closedBall 0 1)ᶜ ∪ U` is a disjoint open separation of the connected
  unbounded region `outside C`, forcing `Disjoint (outside C) U`; since `C = frontier (outside C)`
  meets every open neighbourhood in `outside C`, `U` cannot meet `C`.
* `tube_ti_false_branch_planar_interior_avoid`: projecting the affine plane `{⟪n₀, ·⟫ = a₀}`
  isometrically onto `ℂ` via `normalReferencePlaneCoordinates` gives interior avoidance
  `∀ z ∈ ball 0 1, ∀ θ, X z ≠ γ θ`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Function Topology Metric InnerProductSpace
open scoped Topology RealInnerProductSpace ComplexConjugate

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-! ### Conformal harmonic maps of the disk to `ℂ` are ±holomorphic -/

private theorem tube_ti_false_branch_hasDerivAt_of_cauchy_riemann {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hcr : fderiv ℝ f z I = I * fderiv ℝ f z 1) :
    HasDerivAt f (fderiv ℝ f z 1) z := by
  have hlin : ∀ w : ℂ, fderiv ℝ f z w = w * fderiv ℝ f z 1 := by
    intro w
    have hw : w = w.re • (1 : ℂ) + w.im • I := by
      apply Complex.ext <;> simp [Complex.real_smul]
    calc fderiv ℝ f z w
        = fderiv ℝ f z (w.re • (1 : ℂ) + w.im • I) := congrArg (fderiv ℝ f z) hw
      _ = w.re • fderiv ℝ f z 1 + w.im • fderiv ℝ f z I := by
            rw [map_add, map_smul, map_smul]
      _ = w.re • fderiv ℝ f z 1 + w.im • (I * fderiv ℝ f z 1) := by rw [hcr]
      _ = (w.re • (1 : ℂ) + w.im • I) * fderiv ℝ f z 1 := by
            simp only [Complex.real_smul]; ring
      _ = w * fderiv ℝ f z 1 := by rw [← hw]
  rw [hasDerivAt_iff_isLittleO]
  have heq : (fun w => f w - f z - (w - z) • fderiv ℝ f z 1) =
      fun w => f w - f z - fderiv ℝ f z (w - z) := by
    funext w
    rw [smul_eq_mul, ← hlin]
  rw [heq]
  exact hf.hasFDerivAt.isLittleO

/-- A harmonic weakly conformal map from the open unit disk to `ℂ` is either holomorphic
or antiholomorphic on the open unit disk. -/
theorem tube_ti_false_branch_holomorphic_or_antiholomorphic {F : ℂ → ℂ}
    (harm : ∀ z ∈ ball (0:ℂ) 1, HarmonicAt F z)
    (conf : ∀ z ∈ ball (0:ℂ) 1,
      ⟪fderiv ℝ F z 1, fderiv ℝ F z I⟫ = 0 ∧ ‖fderiv ℝ F z 1‖ = ‖fderiv ℝ F z I‖) :
    AnalyticOnNhd ℂ F (ball (0:ℂ) 1) ∨
      AnalyticOnNhd ℂ (fun z => conj (F z)) (ball (0:ℂ) 1) := by
  let u : ℂ → ℝ := fun z => (F z).re
  let v : ℂ → ℝ := fun z => (F z).im
  have hu : ∀ z ∈ ball (0:ℂ) 1, HarmonicAt u z := fun z hz =>
    (harm z hz).comp_CLM Complex.reCLM
  have hv : ∀ z ∈ ball (0:ℂ) 1, HarmonicAt v z := fun z hz =>
    (harm z hz).comp_CLM Complex.imCLM
  have dF : ∀ z ∈ ball (0:ℂ) 1, DifferentiableAt ℝ F z := fun z hz =>
    (harm z hz).1.differentiableAt (by norm_num)
  have du : ∀ z ∈ ball (0:ℂ) 1, ∀ e : ℂ, fderiv ℝ u z e = (fderiv ℝ F z e).re := by
    intro z hz e
    have h := (Complex.reCLM.hasFDerivAt.comp z (dF z hz).hasFDerivAt).fderiv
    change fderiv ℝ (Complex.reCLM ∘ F) z e = _
    rw [h]
    rfl
  have dv : ∀ z ∈ ball (0:ℂ) 1, ∀ e : ℂ, fderiv ℝ v z e = (fderiv ℝ F z e).im := by
    intro z hz e
    have h := (Complex.imCLM.hasFDerivAt.comp z (dF z hz).hasFDerivAt).fderiv
    change fderiv ℝ (Complex.imCLM ∘ F) z e = _
    rw [h]
    rfl
  let U : ℂ → ℂ := scalarComplexCoefficient u
  let V : ℂ → ℂ := scalarComplexCoefficient v
  have hU : AnalyticOnNhd ℂ U (ball (0:ℂ) 1) := fun z hz =>
    scalarComplexCoefficient_analyticAt (hu z hz)
  have hV : AnalyticOnNhd ℂ V (ball (0:ℂ) 1) := fun z hz =>
    scalarComplexCoefficient_analyticAt (hv z hz)
  let A : ℂ → ℂ := fun z => U z + I * V z
  let B : ℂ → ℂ := fun z => U z - I * V z
  have hA : AnalyticOnNhd ℂ A (ball (0:ℂ) 1) := hU.add (analyticOnNhd_const.mul hV)
  have hB : AnalyticOnNhd ℂ B (ball (0:ℂ) 1) := hU.sub (analyticOnNhd_const.mul hV)
  have prodZero : ∀ z ∈ ball (0:ℂ) 1, A z * B z = 0 := by
    intro z hz
    obtain ⟨horth, heq⟩ := conf z hz
    simp only [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im] at horth
    have hsq : ‖fderiv ℝ F z 1‖ ^ 2 = ‖fderiv ℝ F z I‖ ^ 2 := congrArg (· ^ 2) heq
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply] at hsq
    change (U z + I * V z) * (U z - I * V z) = 0
    unfold U V scalarComplexCoefficient
    rw [du z hz 1, du z hz I, dv z hz 1, dv z hz I]
    apply Complex.ext <;>
      simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re,
        Complex.sub_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.zero_re, Complex.zero_im] <;>
      nlinarith
  by_cases hB0 : ∀ z ∈ ball (0:ℂ) 1, B z = 0
  · left
    have hdiff : DifferentiableOn ℂ F (ball (0:ℂ) 1) := by
      intro z hz
      have hBz := hB0 z hz
      change U z - I * V z = 0 at hBz
      unfold U V scalarComplexCoefficient at hBz
      rw [du z hz 1, du z hz I, dv z hz 1, dv z hz I] at hBz
      have hre := congrArg Complex.re hBz
      have him := congrArg Complex.im hBz
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re,
        Complex.zero_im] at hre him
      have hcr : fderiv ℝ F z I = I * fderiv ℝ F z 1 := by
        apply Complex.ext <;>
          simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im] <;>
          linarith
      exact (tube_ti_false_branch_hasDerivAt_of_cauchy_riemann (dF z hz)
        hcr).differentiableAt.differentiableWithinAt
    exact hdiff.analyticOnNhd isOpen_ball
  · right
    push Not at hB0
    obtain ⟨z₀, hz₀, hBz₀⟩ := hB0
    have hAev : A =ᶠ[𝓝 z₀] 0 := by
      filter_upwards [isOpen_ball.mem_nhds hz₀,
        (hB z₀ hz₀).continuousAt.eventually_ne hBz₀] with w hw hBw
      exact (mul_eq_zero.mp (prodZero w hw)).resolve_right hBw
    have hA0 : ∀ z ∈ ball (0:ℂ) 1, A z = 0 := fun z hz =>
      hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball (0:ℂ) 1).isPreconnected hz₀
        hAev hz
    let G : ℂ → ℂ := fun z => conj (F z)
    have hdiff : DifferentiableOn ℂ G (ball (0:ℂ) 1) := by
      intro z hz
      have hAz := hA0 z hz
      change U z + I * V z = 0 at hAz
      unfold U V scalarComplexCoefficient at hAz
      rw [du z hz 1, du z hz I, dv z hz 1, dv z hz I] at hAz
      have hre := congrArg Complex.re hAz
      have him := congrArg Complex.im hAz
      simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.zero_re, Complex.zero_im] at hre him
      have dG : HasFDerivAt G (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ F z)) z :=
        Complex.conjCLE.hasFDerivAt.comp z (dF z hz).hasFDerivAt
      have hcr : fderiv ℝ G z I = I * fderiv ℝ G z 1 := by
        rw [dG.fderiv]
        change conj (fderiv ℝ F z I) = I * conj (fderiv ℝ F z 1)
        apply Complex.ext <;>
          simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.conj_re,
            Complex.conj_im] <;>
          linarith
      exact (tube_ti_false_branch_hasDerivAt_of_cauchy_riemann dG.differentiableAt
        hcr).differentiableAt.differentiableWithinAt
    exact hdiff.analyticOnNhd isOpen_ball

/-- A nonconstant harmonic weakly conformal map from the open unit disk to `ℂ` has open image. -/
theorem tube_ti_false_branch_plane_isOpen_image {F : ℂ → ℂ}
    (harm : ∀ z ∈ ball (0:ℂ) 1, HarmonicAt F z)
    (conf : ∀ z ∈ ball (0:ℂ) 1,
      ⟪fderiv ℝ F z 1, fderiv ℝ F z I⟫ = 0 ∧ ‖fderiv ℝ F z 1‖ = ‖fderiv ℝ F z I‖)
    (nonconst : ∃ x ∈ ball (0:ℂ) 1, ∃ y ∈ ball (0:ℂ) 1, F x ≠ F y) :
    IsOpen (F '' ball (0:ℂ) 1) := by
  obtain ⟨x, hx, y, hy, hxy⟩ := nonconst
  rcases tube_ti_false_branch_holomorphic_or_antiholomorphic harm conf with hF | hFc
  · rcases hF.is_constant_or_isOpen (convex_ball (0:ℂ) 1).isPreconnected with ⟨c, hc⟩ | hopen
    · exact absurd ((hc x hx).trans (hc y hy).symm) hxy
    · exact hopen (ball (0:ℂ) 1) Subset.rfl isOpen_ball
  · rcases hFc.is_constant_or_isOpen (convex_ball (0:ℂ) 1).isPreconnected with ⟨c, hc⟩ | hopen
    · exact absurd (star_injective ((hc x hx).trans (hc y hy).symm)) hxy
    · have hO : IsOpen ((fun z => conj (F z)) '' ball (0:ℂ) 1) :=
        hopen (ball (0:ℂ) 1) Subset.rfl isOpen_ball
      have heq : F '' ball (0:ℂ) 1 =
          Complex.conjCLE.toHomeomorph '' ((fun z => conj (F z)) '' ball (0:ℂ) 1) := by
        rw [image_image]
        refine image_congr fun z _ => ?_
        change F z = conj (conj (F z))
        exact (Complex.conj_conj (F z)).symm
      rw [heq]
      exact Complex.conjCLE.toHomeomorph.isOpenMap _ hO

/-! ### Open interior image avoids a Jordan boundary -/

/-- A continuous map of the closed unit disk to `ℂ` whose open-disk image is open and whose
boundary maps into a Jordan curve `C` cannot map any interior point onto `C`. -/
theorem tube_ti_false_branch_open_image_avoids_jordan {F : ℂ → ℂ}
    (cont : ContinuousOn F (closedBall (0:ℂ) 1))
    (openImg : IsOpen (F '' ball (0:ℂ) 1))
    {C : Set ℂ} (jordan : param_disk_minp_jordan C)
    (bdy : ∀ z ∈ sphere (0:ℂ) 1, F z ∈ C) :
    ∀ z ∈ ball (0:ℂ) 1, F z ∉ C := by
  have sep := Schoenflies.jordan_curve_theorem jordan
  set O : Set ℂ := param_disk_minp_outside C
  have hOeq : param_disk_minp_plane.symm '' Schoenflies.outside (param_disk_minp_plane '' C) = O :=
    congrFun param_disk_minp_plane.image_symm _
  have Oconn : IsPreconnected O := by
    rw [← hOeq]
    exact sep.isConnected_outside.isPreconnected.image _
      param_disk_minp_plane.symm.continuous.continuousOn
  have Ounb : ¬ Bornology.IsBounded O := by
    intro hB
    obtain ⟨R, hR⟩ := hB.exists_norm_le
    apply sep.not_isBounded_outside
    refine (isBounded_closedBall (x := (0 : Schoenflies.Plane)) (r := R)).subset fun p hp => ?_
    have hz : param_disk_minp_plane.symm p ∈ O := by
      change param_disk_minp_plane (param_disk_minp_plane.symm p) ∈
        Schoenflies.outside (param_disk_minp_plane '' C)
      rwa [param_disk_minp_plane.apply_symm_apply]
    rw [mem_closedBall, dist_zero_right]
    have hnorm : ‖p‖ = ‖param_disk_minp_plane.symm p‖ := by
      have := param_disk_minp_plane_norm (param_disk_minp_plane.symm p)
      rwa [param_disk_minp_plane.apply_symm_apply] at this
    rw [hnorm]
    exact hR _ hz
  set K : Set ℂ := F '' closedBall (0:ℂ) 1
  have Kcomp : IsCompact K := (isCompact_closedBall (0:ℂ) 1).image_of_continuousOn cont
  set U : Set ℂ := F '' ball (0:ℂ) 1
  have hUK : U ⊆ K := image_mono ball_subset_closedBall
  have hdisj : Disjoint Kᶜ U := disjoint_compl_left_iff_subset.mpr hUK
  have hcover : O ⊆ Kᶜ ∪ U := by
    intro y hy
    by_cases hyK : y ∈ K
    · right
      obtain ⟨z, hz, rfl⟩ := hyK
      rcases (mem_closedBall.mp hz).lt_or_eq with hlt | heq
      · exact ⟨z, mem_ball.mpr hlt, rfl⟩
      · exact absurd (bdy z (mem_sphere.mpr heq)) (param_disk_minp_outside_not_mem hy)
    · exact Or.inl hyK
  have hmeet : (O ∩ Kᶜ).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hsub : O ⊆ K := fun y hy => by
      by_contra hyK
      have : y ∈ O ∩ Kᶜ := ⟨hy, hyK⟩
      rw [hemp] at this
      exact this
    exact Ounb (Kcomp.isBounded.subset hsub)
  have hOKc : O ⊆ Kᶜ :=
    Oconn.subset_left_of_subset_union Kcomp.isClosed.isOpen_compl openImg hdisj hcover hmeet
  have hdisjOU : Disjoint O U := hdisj.mono_left hOKc
  intro z hz hFzC
  have hcl : F z ∈ closure O := by
    have hfr : F z ∈ frontier O := by
      rw [param_disk_minp_frontier_outside jordan]
      exact hFzC
    exact hfr.1
  obtain ⟨y, hyU, hyO⟩ := mem_closure_iff.mp hcl U openImg ⟨z, hz, rfl⟩
  exact Set.disjoint_left.mp hdisjOU hyO hyU

/-! ### Planar interior avoidance in `ℝ³` -/

/-- A harmonic weakly conformal disk in an affine plane of `ℝ³` whose boundary maps onto an
embedded loop via a surjective phase cannot map any interior point onto the loop. -/
theorem tube_ti_false_branch_planar_interior_avoid {X : ℂ → 𝔼}
    (cont : ContinuousOn X (closedBall (0:ℂ) 1))
    (harm : ∀ z ∈ ball (0:ℂ) 1, HarmonicAt X z)
    (conf : ∀ z ∈ ball (0:ℂ) 1,
      ⟪fderiv ℝ X z 1, fderiv ℝ X z I⟫ = 0 ∧ ‖fderiv ℝ X z 1‖ = ‖fderiv ℝ X z I‖)
    {γ : OrientationCircle → 𝔼} (γcont : Continuous γ) (γinj : Function.Injective γ)
    {σ : OrientationCircle → OrientationCircle} (σsurj : Function.Surjective σ)
    (trace : ∀ a, X (orientationRay a) = γ (σ a))
    {n₀ : 𝔼} (hn₀ : ‖n₀‖ = 1) {a₀ : ℝ}
    (planar : ∀ z ∈ closedBall (0:ℂ) 1, ⟪n₀, X z⟫ = a₀) :
    ∀ z ∈ ball (0:ℂ) 1, ∀ θ, X z ≠ γ θ := by
  let e : normalReferencePlane n₀ ≃ₗᵢ[ℝ] ℂ := (normalReferencePlaneCoordinates hn₀).symm
  let P : 𝔼 →L[ℝ] ℂ :=
    e.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (normalReferencePlane n₀).orthogonalProjectionOnto
  have projMem : ∀ (u : 𝔼) (hu : ⟪n₀, u⟫ = 0),
      (normalReferencePlane n₀).orthogonalProjectionOnto u =
        ⟨u, (normalReferencePlane_mem n₀ u).mpr (by rw [real_inner_comm]; exact hu)⟩ := by
    intro u hu
    apply Subtype.ext
    rw [normalReferencePlane_projection hn₀ u, fixedNormalProjection_apply, projectedTangentVelocity]
    change u - ⟪u, n₀⟫ • n₀ = u
    rw [real_inner_comm, hu, zero_smul, sub_zero]
  have Pinner : ∀ u v : 𝔼, ⟪n₀, u⟫ = 0 → ⟪n₀, v⟫ = 0 → ⟪P u, P v⟫ = ⟪u, v⟫ := by
    intro u v hu hv
    change ⟪e ((normalReferencePlane n₀).orthogonalProjectionOnto u),
      e ((normalReferencePlane n₀).orthogonalProjectionOnto v)⟫ = ⟪u, v⟫
    rw [e.inner_map_map, projMem u hu, projMem v hv]
    rfl
  have Pnorm : ∀ u : 𝔼, ⟪n₀, u⟫ = 0 → ‖P u‖ = ‖u‖ := by
    intro u hu
    change ‖e ((normalReferencePlane n₀).orthogonalProjectionOnto u)‖ = ‖u‖
    rw [e.norm_map, projMem u hu]
    rfl
  have Pinj : ∀ x y : 𝔼, ⟪n₀, x⟫ = a₀ → ⟪n₀, y⟫ = a₀ → P x = P y → x = y := by
    intro x y hx hy hxy
    have horth : ⟪n₀, x - y⟫ = 0 := by rw [inner_sub_right, hx, hy, sub_self]
    have h0 : ‖x - y‖ = 0 := by
      rw [← Pnorm (x - y) horth, map_sub, hxy, sub_self, norm_zero]
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  have γplanar : ∀ θ, ⟪n₀, γ θ⟫ = a₀ := by
    intro θ
    obtain ⟨α, rfl⟩ := σsurj θ
    rw [← trace α]
    exact planar (orientationRay α) (by simp [mem_closedBall, dist_zero_right])
  let F : ℂ → ℂ := P ∘ X
  have contF : ContinuousOn F (closedBall (0:ℂ) 1) := P.continuous.comp_continuousOn cont
  have harmF : ∀ z ∈ ball (0:ℂ) 1, HarmonicAt F z := fun z hz => (harm z hz).comp_CLM P
  have confF : ∀ z ∈ ball (0:ℂ) 1,
      ⟪fderiv ℝ F z 1, fderiv ℝ F z I⟫ = 0 ∧ ‖fderiv ℝ F z 1‖ = ‖fderiv ℝ F z I‖ := by
    intro z hz
    have dX : DifferentiableAt ℝ X z := (harm z hz).1.differentiableAt (by norm_num)
    have hloc : (fun w => ⟪n₀, X w⟫) =ᶠ[𝓝 z] fun _ => a₀ := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      exact planar w (ball_subset_closedBall hw)
    have hderiv0 : fderiv ℝ (fun w => ⟪n₀, X w⟫) z = 0 := by
      rw [hloc.fderiv_eq, fderiv_const_apply]
    have htan : ∀ v : ℂ, ⟪n₀, fderiv ℝ X z v⟫ = 0 := by
      intro v
      have h := ((innerSL ℝ n₀).hasFDerivAt.comp z dX.hasFDerivAt).fderiv
      have hfun : (innerSL ℝ n₀ ∘ X) = fun w => ⟪n₀, X w⟫ := rfl
      rw [hfun, hderiv0] at h
      have hv := congrArg (fun L : ℂ →L[ℝ] ℝ => L v) h.symm
      simpa using hv
    have hdF : fderiv ℝ F z = P.comp (fderiv ℝ X z) :=
      (P.hasFDerivAt.comp z dX.hasFDerivAt).fderiv
    have hdF1 : fderiv ℝ F z 1 = P (fderiv ℝ X z 1) := by rw [hdF]; rfl
    have hdFI : fderiv ℝ F z I = P (fderiv ℝ X z I) := by rw [hdF]; rfl
    rw [hdF1, hdFI, Pinner _ _ (htan 1) (htan I), Pnorm _ (htan 1), Pnorm _ (htan I)]
    exact conf z hz
  have nonconstF : ∃ x ∈ ball (0:ℂ) 1, ∃ y ∈ ball (0:ℂ) 1, F x ≠ F y := by
    by_contra h
    push Not at h
    have eqBall : EqOn F (fun _ => F 0) (ball (0:ℂ) 1) := fun z hz =>
      h z hz 0 (mem_ball_self one_pos)
    have eqClosed : EqOn F (fun _ => F 0) (closedBall (0:ℂ) 1) :=
      eqBall.of_subset_closure contF continuousOn_const ball_subset_closedBall
        (closure_ball (0:ℂ) one_ne_zero).symm.subset
    have hhalfNe : ((1 / 2 : ℝ) : OrientationCircle) ≠ 0 := by
      intro h0
      have hmem : (1 / 2 : ℝ) ∈ Ico (0 : ℝ) 1 := by norm_num
      have := (AddCircle.coe_eq_zero_iff_of_mem_Ico hmem).mp h0
      norm_num at this
    obtain ⟨α₁, hα₁⟩ := σsurj 0
    obtain ⟨α₂, hα₂⟩ := σsurj ((1 / 2 : ℝ) : OrientationCircle)
    have hray : ∀ a : OrientationCircle, orientationRay a ∈ closedBall (0:ℂ) 1 := fun a => by
      simp [mem_closedBall, dist_zero_right]
    have hFeq : F (orientationRay α₁) = F (orientationRay α₂) :=
      (eqClosed (hray α₁)).trans (eqClosed (hray α₂)).symm
    change P (X (orientationRay α₁)) = P (X (orientationRay α₂)) at hFeq
    rw [trace α₁, trace α₂, hα₁, hα₂] at hFeq
    have hγeq := Pinj _ _ (γplanar 0) (γplanar ((1 / 2 : ℝ) : OrientationCircle)) hFeq
    exact hhalfNe (γinj hγeq).symm
  have openImg : IsOpen (F '' ball (0:ℂ) 1) :=
    tube_ti_false_branch_plane_isOpen_image harmF confF nonconstF
  let C : Set ℂ := range (P ∘ γ)
  have jordanC : param_disk_minp_jordan C := by
    let g : sphere (0:ℂ) 1 → Schoenflies.Plane := fun u =>
      param_disk_minp_plane (P (γ (orientationCircleHomeomorph.symm ⟨u.1, u.2⟩)))
    have gcont : Continuous g := by
      have hcast : Continuous (fun u : sphere (0:ℂ) 1 => (⟨u.1, u.2⟩ : Circle)) :=
        continuous_subtype_val.subtype_mk _
      exact param_disk_minp_plane.continuous.comp
        (P.continuous.comp (γcont.comp (orientationCircleHomeomorph.symm.continuous.comp hcast)))
    have ginj : Function.Injective g := by
      intro u₁ u₂ hu
      have h1 : P (γ (orientationCircleHomeomorph.symm ⟨u₁.1, u₁.2⟩)) =
          P (γ (orientationCircleHomeomorph.symm ⟨u₂.1, u₂.2⟩)) :=
        param_disk_minp_plane.injective hu
      have h2 := γinj (Pinj _ _ (γplanar _) (γplanar _) h1)
      have h3 : (⟨u₁.1, u₁.2⟩ : Circle) = ⟨u₂.1, u₂.2⟩ :=
        orientationCircleHomeomorph.symm.injective h2
      exact Subtype.ext (congrArg Subtype.val h3)
    have hrange : range g = param_disk_minp_plane '' C := by
      ext p
      constructor
      · rintro ⟨u, rfl⟩
        exact ⟨P (γ (orientationCircleHomeomorph.symm ⟨u.1, u.2⟩)), ⟨_, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨θ, rfl⟩, rfl⟩
        let c : Circle := orientationCircleHomeomorph θ
        refine ⟨⟨c.1, c.2⟩, ?_⟩
        change param_disk_minp_plane (P (γ (orientationCircleHomeomorph.symm c))) = _
        rw [orientationCircleHomeomorph.symm_apply_apply]
        rfl
    unfold param_disk_minp_jordan
    rw [← hrange]
    exact circle_embedding_is_jordan (gcont.isClosedEmbedding ginj).isEmbedding
  have bdyF : ∀ z ∈ sphere (0:ℂ) 1, F z ∈ C := by
    intro z hz
    have hnorm : ‖z‖ = 1 := by simpa using hz
    have hz0 : z ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hnorm
      exact zero_ne_one hnorm
    have hray : orientationRay (planeOrientationDirection z) = z := by
      have := planeOrientationDirection_reconstruct hz0
      rwa [hnorm, one_smul] at this
    refine ⟨σ (planeOrientationDirection z), ?_⟩
    change P (γ (σ (planeOrientationDirection z))) = P (X z)
    rw [← trace, hray]
  have avoids := tube_ti_false_branch_open_image_avoids_jordan contF openImg jordanC bdyF
  intro z hz θ hEq
  exact avoids z hz ⟨θ, by change P (γ θ) = P (X z); rw [hEq]⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.tube_ti_false_branch_holomorphic_or_antiholomorphic
#print axioms TwoAxisHelicoid.tube_ti_false_branch_plane_isOpen_image
#print axioms TwoAxisHelicoid.tube_ti_false_branch_open_image_avoids_jordan
#print axioms TwoAxisHelicoid.tube_ti_false_branch_planar_interior_avoid
