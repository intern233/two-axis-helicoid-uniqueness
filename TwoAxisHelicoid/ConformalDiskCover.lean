import TwoAxisHelicoid.TubeGreenDisk
import TwoAxisHelicoid.MinimalChartComplexData
import TwoAxisHelicoid.EmbeddedMinimalParametrization

/-!
# Conformal harmonic disks covering compact parts of a minimal surface

CM II Lemma 2.6 is proved in one conformal harmonic chart, so the domains `Ω_j` of CM II
Lemma 2.15 (and the sector of Theorem 0.4) must lie in a single conformal parametrization.
This module shows that such parametrizations exist, by the Green-function uniformization of
the repository (no new assumption):

`minimal_surface_conformal_disk_cover`: let `M ≃ₜ ℂ` carry a holomorphic atlas in which the
embedded minimal surface `Y` is conformal (for instance the atlas of
`smooth_minimal_manifold_induced_complex_structure`). For every compact `K ⊆ M` there is a map
`X : ℂ → ℝ³` which on the unit disk is harmonic, conformal, regular and injective, takes
values on the surface, and covers `Y(K)`.

The construction:
- `marked_disk_dirichlet_green` gives a Green modulus on a marked ball containing `K`;
- `disk_coordinate_from_green_modulus` gives a biholomorphism `F` onto the unit disk;
- `X = Y ∘ F⁻¹`.

Near each point, `X` is a conformal chart expression composed with a holomorphic function of
nonzero derivative (`tube_univalent_local_inverse`). So `X` is conformal
(`conformalCoordinateDerivatives_comp_holomorphic`) and minimal
(`embedded_minimal_surface_parameter`), hence harmonic (`conformal_minimal_chart_harmonicAt`).
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Filter Topology Function Metric Complex InnerProductSpace
open scoped Topology ContDiff Manifold

/-- Conformality is preserved by holomorphic reparametrization. -/
theorem conformalCoordinateDerivatives_comp_holomorphic {Φ : ℂ → Fin 3 → ℝ} {g : ℂ → ℂ}
    {w c : ℂ} (hΦ : DifferentiableAt ℝ Φ (g w)) (hg : HasDerivAt g c w)
    (conf : ConformalCoordinateDerivatives Φ (g w)) :
    ConformalCoordinateDerivatives (Φ ∘ g) w := by
  have hcomp : HasFDerivAt (Φ ∘ g) ((fderiv ℝ Φ (g w)).comp
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c).restrictScalars ℝ)) w :=
    hΦ.hasFDerivAt.comp w (hg.hasFDerivAt.restrictScalars ℝ)
  rw [conformalCoordinateDerivatives_iff_dot hcomp.differentiableAt, hcomp.fderiv]
  rw [conformalCoordinateDerivatives_iff_dot hΦ] at conf
  obtain ⟨h1, h2⟩ := conf
  have ev : ∀ v : ℂ, ((fderiv ℝ Φ (g w)).comp
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c).restrictScalars ℝ)) v =
        fderiv ℝ Φ (g w) (v * c) := by
    intro v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul]
  rw [ev, ev]
  have lin : ∀ u : ℂ, fderiv ℝ Φ (g w) u =
      u.re • fderiv ℝ Φ (g w) 1 + u.im • fderiv ℝ Φ (g w) I := by
    intro u
    have : u = u.re • (1:ℂ) + u.im • I := by apply Complex.ext <;> simp
    conv_lhs => rw [this]
    rw [map_add, map_smul, map_smul]
  rw [lin (1 * c), lin (I * c)]
  obtain ⟨A, hA⟩ : ∃ A, A = fderiv ℝ Φ (g w) 1 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = fderiv ℝ Φ (g w) I := ⟨_, rfl⟩
  rw [← hA, ← hB] at h1 h2 ⊢
  simp only [one_mul, I_mul_re, I_mul_im, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, smul_eq_mul]
  rw [dotProduct_comm B A, h2, ← h1]
  constructor <;> ring

/-- **Conformal harmonic disks cover compact parts of an embedded minimal surface.** -/
theorem minimal_surface_conformal_disk_cover {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ,ℂ) ω M] {Y : M → Fin 3 → ℝ}
    (embedded : IsEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (conformal : ∀ x : M, ∀ y ∈ (chartAt ℂ x).target,
      ConformalCoordinateDerivatives (Y ∘ (chartAt ℂ x).symm) y)
    (T : M ≃ₜ ℂ) {K : Set M} (hK : IsCompact K) :
    ∃ X : ℂ → Fin 3 → ℝ,
      (∀ w ∈ ball (0:ℂ) 1, (∀ j, HarmonicAt (fun z => X z j) w) ∧
        ConformalCoordinateDerivatives X w ∧ Injective (fderiv ℝ X w)) ∧
      InjOn X (ball (0:ℂ) 1) ∧ (∀ w ∈ ball (0:ℂ) 1, X w ∈ range Y) ∧
      ∀ k ∈ K, ∃ w ∈ ball (0:ℂ) 1, X w = Y k := by
  classical
  -- a marked ball containing `K`
  obtain ⟨R₀, hR₀⟩ := (hK.image T.continuous).isBounded.subset_ball (0:ℂ)
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = max R₀ 1 := ⟨_, rfl⟩
  have Rpos : 0 < R := by rw [hR]; exact lt_of_lt_of_le one_pos (le_max_right _ _)
  have KD : ∀ k ∈ K, k ∈ markedBallDomain T R := by
    intro k hk
    show T k ∈ ball (0:ℂ) R
    exact ball_subset_ball (by rw [hR]; exact le_max_left _ _) (hR₀ ⟨k, hk, rfl⟩)
  -- the Green coordinate of the marked ball
  obtain ⟨p, ρ, hρ⟩ := marked_disk_dirichlet_green T Rpos
  obtain ⟨F, Fhol, Finj, Frange, _⟩ :=
    disk_coordinate_from_green_modulus (markedBallPlaneHomeomorph T Rpos) hρ
  have : Nonempty (markedBallDomain T R) := ⟨p⟩
  have FG : ∀ w ∈ ball (0:ℂ) 1, F (invFun F w) = w := fun w hw =>
    invFun_eq (by rw [← Frange] at hw; exact hw)
  let X : ℂ → Fin 3 → ℝ := fun w => Y ((invFun F w : markedBallDomain T R) : M)
  -- the local structure of `X`
  have localX : ∀ w ∈ ball (0:ℂ) 1, ∃ (x : M) (g : ℂ → ℂ), AnalyticAt ℂ g w ∧
      deriv g w ≠ 0 ∧ g w ∈ (chartAt ℂ x).target ∧
      X =ᶠ[𝓝 w] (Y ∘ (chartAt ℂ x).symm) ∘ g := by
    intro w hw
    obtain ⟨x', hx'⟩ : ∃ x', x' = invFun F w := ⟨_, rfl⟩
    have Fx : F x' = w := by rw [hx']; exact FG w hw
    obtain ⟨g, ag, g0, dg0, near⟩ := tube_univalent_local_inverse Fhol Finj x'
    rw [Fx] at ag g0 dg0 near
    have hat : chartAt ℂ x' x' ∈ (chartAt ℂ x').target :=
      (chartAt ℂ x').map_source (mem_chart_source ℂ x')
    refine ⟨(x' : M), g, ag, dg0, ?_, ?_⟩
    · rw [g0]
      exact (tube_opens_chart_symm (markedBallDomain T R) x' hat).2
    · filter_upwards [near] with y hy
      show Y ((invFun F y : markedBallDomain T R) : M) = Y ((chartAt ℂ (x' : M)).symm (g y))
      rw [hy.2]
      exact congrArg Y (tube_opens_chart_symm (markedBallDomain T R) x' hy.1).1
  -- smoothness, conformality, regularity and minimality on the disk
  have pointData : ∀ w ∈ ball (0:ℂ) 1, ContDiffAt ℝ ∞ X w ∧ ConformalCoordinateDerivatives X w ∧
      Injective (fderiv ℝ X w) ∧ coordinateMeanCurvature X w = 0 := by
    intro w hw
    obtain ⟨x, g, ag, dg0, gt, eqX⟩ := localX w hw
    obtain ⟨Φs, Φi⟩ := regular x (g w) gt
    have gC : ContDiffAt ℝ ∞ g w := ag.contDiffAt.restrict_scalars ℝ
    have smooth : ContDiffAt ℝ ∞ X w := (Φs.comp w gC).congr_of_eventuallyEq eqX
    have hgd : HasDerivAt g (deriv g w) w := ag.differentiableAt.hasDerivAt
    have hfd : HasFDerivAt ((Y ∘ (chartAt ℂ x).symm) ∘ g)
        ((fderiv ℝ (Y ∘ (chartAt ℂ x).symm) (g w)).comp
          ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv g w)).restrictScalars ℝ)) w :=
      (Φs.differentiableAt (by simp)).hasFDerivAt.comp w (hgd.hasFDerivAt.restrictScalars ℝ)
    have fdX : fderiv ℝ X w = (fderiv ℝ (Y ∘ (chartAt ℂ x).symm) (g w)).comp
        ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv g w)).restrictScalars ℝ) := by
      rw [eqX.fderiv_eq]
      exact hfd.fderiv
    refine ⟨smooth, ?_, ?_, ?_⟩
    · have := conformalCoordinateDerivatives_comp_holomorphic (Φs.differentiableAt (by simp))
        hgd (conformal x (g w) gt)
      unfold ConformalCoordinateDerivatives at this ⊢
      have hcomp : ∀ j : Fin 3, fderiv ℝ (fun z => X z j) w =
          fderiv ℝ (fun z => ((Y ∘ (chartAt ℂ x).symm) ∘ g) z j) w := by
        intro j
        apply Filter.EventuallyEq.fderiv_eq
        filter_upwards [eqX] with z hz
        rw [hz]
      simp only [hcomp]
      exact this
    · intro a b hab
      rw [fdX] at hab
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
        ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul] at hab
      exact mul_right_cancel₀ dg0 (Φi hab)
    · exact embedded_minimal_surface_parameter embedded regular minimal
        (s := fun z => ((invFun F z : markedBallDomain T R) : M)) smooth
  have harmonic : ∀ w ∈ ball (0:ℂ) 1, HarmonicAt X w := by
    intro w hw
    have near : ∀ᶠ z in 𝓝 w, z ∈ ball (0:ℂ) 1 := isOpen_ball.mem_nhds hw
    exact conformal_minimal_chart_harmonicAt ((pointData w hw).1.of_le (by norm_num))
      (near.mono fun z hz => (pointData z hz).2.1) (near.mono fun z hz => (pointData z hz).2.2.1)
      (near.mono fun z hz => (pointData z hz).2.2.2)
  refine ⟨X, fun w hw => ⟨fun j => (harmonic w hw).comp_CLM
      (ContinuousLinearMap.proj j : (Fin 3 → ℝ) →L[ℝ] ℝ), (pointData w hw).2.1,
      (pointData w hw).2.2.1⟩, ?_, ?_, ?_⟩
  · intro w₁ hw₁ w₂ hw₂ h
    have h' := Subtype.val_injective (embedded.injective h)
    have := congrArg F h'
    rwa [FG w₁ hw₁, FG w₂ hw₂] at this
  · intro w _
    exact ⟨_, rfl⟩
  · intro k hk
    let xk : markedBallDomain T R := ⟨k, KD k hk⟩
    refine ⟨F xk, ?_, ?_⟩
    · rw [← Frange]; exact ⟨xk, rfl⟩
    · show Y ((invFun F (F xk) : markedBallDomain T R) : M) = Y k
      rw [leftInverse_invFun Finj xk]

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.minimal_surface_conformal_disk_cover
