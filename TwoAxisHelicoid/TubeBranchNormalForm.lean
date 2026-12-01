import TwoAxisHelicoid.HarmonicRegularLocus
import TwoAxisHelicoid.HolomorphicNullImmersion
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.MeanValue

/-!
Local normal form of a weakly conformal harmonic map at a branch point.

Let `X` be harmonic and weakly conformal near `z₀`, with holomorphic null
derivative `Φ = immersionComplexCoefficient X` (`Φ = X_x - i X_y`, analytic by
`scalarComplexCoefficient_analyticAt`, null by `immersionComplexCoefficient_null`)
not vanishing identically near `z₀`. Then
* `Φ(z) = (z-z₀)^m Ψ(z)` with `Ψ` analytic, `Ψ(z₀) ≠ 0` and `Ψ(z₀)` null
  (`ComplexNull`);
* with `a = Ψ(z₀)/(m+1)` (so `a ≠ 0` and `a·a = 0`),
  `X(z) = X(z₀) + Re(a (z-z₀)^{m+1}) + O(|z-z₀|^{m+2})`.
The order `m` is the branching order: `m = 0` exactly at regular points
(`harmonic_conformal_regular_iff_coefficient_ne_zero`). The remainder bound
comes from the mean value inequality on balls around `z₀`, with the
derivative of the remainder equal to `Re((z-z₀)^m (Ψ(z)-Ψ(z₀)) dz)`.

For a nonconstant map on a connected domain the non-vanishing hypothesis is
automatic (identity theorem, `harmonic_nonconstant_has_nonzero_coefficient`).

Reuses `immersionComplexCoefficient`, `immersionComplexCoefficient_hasFDerivAt`,
`immersionComplexCoefficient_null`, `scalarComplexCoefficient_analyticAt`
(HarmonicComplexCoefficient), `nullRealDerivative`, `coordinateRealPart`,
`realPart_primitive_hasFDerivAt` (HolomorphicNullImmersion),
`harmonic_nonconstant_has_nonzero_coefficient` (HarmonicRegularLocus), and
Mathlib's `AnalyticAt.exists_eventuallyEq_pow_smul_nonzero_iff`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Metric Filter Topology InnerProductSpace
open scoped Topology

theorem complexNull_of_smul {c : ℂ} (hc : c≠0) {p : Fin 3 → ℂ} (h : ComplexNull (c•p)) :
    ComplexNull p := by
  unfold ComplexNull at h ⊢
  simp only [Pi.smul_apply,smul_eq_mul] at h
  have h' : c^2*((p 0)^2+(p 1)^2+(p 2)^2)=0 := by rw [← h]; ring
  rcases mul_eq_zero.mp h' with h1|h1
  · exact absurd ((pow_eq_zero_iff two_ne_zero).mp h1) hc
  · exact h1

theorem nullRealDerivative_sub (p q : Fin 3 → ℂ) :
    nullRealDerivative (p-q)=nullRealDerivative p-nullRealDerivative q := by
  ext w j
  simp [mul_sub]

theorem nullRealDerivative_norm_le (p : Fin 3 → ℂ) : ‖nullRealDerivative p‖≤‖p‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w => ?_
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
  rw [nullRealDerivative_apply,Real.norm_eq_abs]
  calc |(w*p j).re| ≤ ‖w*p j‖ := Complex.abs_re_le_norm _
    _ = ‖w‖*‖p j‖ := norm_mul _ _
    _ ≤ ‖w‖*‖p‖ := mul_le_mul_of_nonneg_left (norm_le_pi_norm p j) (norm_nonneg _)
    _ = ‖p‖*‖w‖ := mul_comm _ _

/-- **Branch-point normal form** of a weakly conformal harmonic map. -/
theorem harmonic_conformal_branch_normal_form {X : ℂ → Fin 3 → ℝ} {z₀ : ℂ}
    (harmonic : ∀ᶠ z in 𝓝 z₀,∀ j,HarmonicAt (fun w => X w j) z)
    (conformal : ∀ᶠ z in 𝓝 z₀,ConformalCoordinateDerivatives X z)
    (nonflat : ¬∀ᶠ z in 𝓝 z₀,immersionComplexCoefficient X z=0) :
    ∃ (m : ℕ) (Ψ : ℂ → Fin 3 → ℂ),AnalyticAt ℂ Ψ z₀ ∧ Ψ z₀≠0 ∧ ComplexNull (Ψ z₀) ∧
      (∀ᶠ z in 𝓝 z₀,immersionComplexCoefficient X z=(z-z₀)^m•Ψ z) ∧
      ∃ C : ℝ,∀ᶠ z in 𝓝 z₀,
        ‖X z-X z₀-coordinateRealPart ((z-z₀)^(m+1)•(((m:ℂ)+1)⁻¹•Ψ z₀))‖≤C*‖z-z₀‖^(m+2) := by
  have anΦ : AnalyticAt ℂ (immersionComplexCoefficient X) z₀ :=
    AnalyticAt.pi fun j => scalarComplexCoefficient_analyticAt (harmonic.self_of_nhds j)
  obtain ⟨m,Ψ,anΨ,Ψ0,fac⟩ := anΦ.exists_eventuallyEq_pow_smul_nonzero_iff.mpr nonflat
  -- the leading coefficient is null
  have nullΨ : ComplexNull (Ψ z₀) := by
    let q : ℂ → ℂ := fun z => (Ψ z 0)^2+(Ψ z 1)^2+(Ψ z 2)^2
    have qc : ContinuousAt q z₀ := by
      have h := anΨ.continuousAt
      have c0 : ContinuousAt (fun z => Ψ z 0) z₀ := (continuous_apply 0).continuousAt.comp h
      have c1 : ContinuousAt (fun z => Ψ z 1) z₀ := (continuous_apply 1).continuousAt.comp h
      have c2 : ContinuousAt (fun z => Ψ z 2) z₀ := (continuous_apply 2).continuousAt.comp h
      exact ((c0.pow 2).add (c1.pow 2)).add (c2.pow 2)
    have ev : ∀ᶠ z in 𝓝[≠] z₀,q z=0 := by
      filter_upwards [nhdsWithin_le_nhds (fac.and conformal),self_mem_nhdsWithin] with z hz hne
      have hnull := immersionComplexCoefficient_null hz.2
      rw [hz.1] at hnull
      exact complexNull_of_smul (pow_ne_zero _ (sub_ne_zero.mpr hne)) hnull
    have lim1 : Tendsto q (𝓝[≠] z₀) (𝓝 (q z₀)) := qc.tendsto.mono_left nhdsWithin_le_nhds
    have lim2 : Tendsto q (𝓝[≠] z₀) (𝓝 0) := tendsto_const_nhds.congr' (ev.mono fun z h => h.symm)
    exact tendsto_nhds_unique lim1 lim2
  refine ⟨m,Ψ,anΨ,Ψ0,nullΨ,fac,?_⟩
  -- local Lipschitz bound for `Ψ`
  obtain ⟨L,hL⟩ := anΨ.differentiableAt.hasFDerivAt.isBigO_sub.bound
  have hL' : ∀ᶠ z in 𝓝 z₀,‖Ψ z-Ψ z₀‖≤max L 0*‖z-z₀‖ :=
    hL.mono fun z h => h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  obtain ⟨δ,δpos,hδ⟩ := Metric.eventually_nhds_iff.mp (harmonic.and (fac.and hL'))
  refine ⟨max L 0,?_⟩
  filter_upwards [Metric.ball_mem_nhds z₀ δpos] with z hz
  -- the remainder and its derivative
  let a : Fin 3 → ℂ := ((m:ℂ)+1)⁻¹•Ψ z₀
  let h : ℂ → Fin 3 → ℝ := fun ζ => X ζ-X z₀-coordinateRealPart ((ζ-z₀)^(m+1)•a)
  have m1 : ((m:ℂ)+1)≠0 := by exact_mod_cast Nat.succ_ne_zero m
  have deriv_h : ∀ ζ∈ball z₀ δ,HasFDerivAt h
      (nullRealDerivative (immersionComplexCoefficient X ζ)-
        nullRealDerivative ((((m+1:ℕ):ℂ)*(ζ-z₀)^(m+1-1)*1)•a)) ζ := by
    intro ζ hζ
    have harm := (hδ hζ).1
    have dX : DifferentiableAt ℝ X ζ :=
      (analyticAt_pi_iff.mpr fun j => _root_.HarmonicAt.analyticAt (harm j)).differentiableAt
    have hX := immersionComplexCoefficient_hasFDerivAt dX
    have hP : HasDerivAt (fun w => (w-z₀)^(m+1)•a) ((((m+1:ℕ):ℂ)*(ζ-z₀)^(m+1-1)*1)•a) ζ :=
      (((hasDerivAt_id ζ).sub_const z₀).pow (m+1)).smul_const a
    exact (hX.sub_const (X z₀)).sub (realPart_primitive_hasFDerivAt hP)
  have bound : ∀ ζ∈closedBall z₀ ‖z-z₀‖,
      ‖nullRealDerivative (immersionComplexCoefficient X ζ)-
        nullRealDerivative ((((m+1:ℕ):ℂ)*(ζ-z₀)^(m+1-1)*1)•a)‖≤max L 0*‖z-z₀‖^(m+1) := by
    intro ζ hζ
    have hζ' : ζ∈ball z₀ δ := by
      rw [mem_closedBall,dist_eq_norm] at hζ
      rw [mem_ball,dist_eq_norm]
      exact hζ.trans_lt (by simpa [dist_eq_norm] using hz)
    obtain ⟨_,hf,hl⟩ := hδ hζ'
    have eq : immersionComplexCoefficient X ζ-(((m+1:ℕ):ℂ)*(ζ-z₀)^(m+1-1)*1)•a=
        (ζ-z₀)^m•(Ψ ζ-Ψ z₀) := by
      rw [hf]
      simp only [a,Nat.add_sub_cancel,mul_one,smul_smul,smul_sub]
      congr 1
      rw [show (((m+1:ℕ):ℂ)*(ζ-z₀)^m*((m:ℂ)+1)⁻¹)=(ζ-z₀)^m by
        push_cast
        field_simp]
    have dist : ‖ζ-z₀‖≤‖z-z₀‖ := by rwa [mem_closedBall,dist_eq_norm] at hζ
    rw [← nullRealDerivative_sub,eq]
    calc ‖nullRealDerivative ((ζ-z₀)^m•(Ψ ζ-Ψ z₀))‖ ≤ ‖(ζ-z₀)^m•(Ψ ζ-Ψ z₀)‖ :=
          nullRealDerivative_norm_le _
      _ = ‖ζ-z₀‖^m*‖Ψ ζ-Ψ z₀‖ := by rw [norm_smul,norm_pow]
      _ ≤ ‖ζ-z₀‖^m*(max L 0*‖ζ-z₀‖) := mul_le_mul_of_nonneg_left hl (by positivity)
      _ = max L 0*‖ζ-z₀‖^(m+1) := by ring
      _ ≤ max L 0*‖z-z₀‖^(m+1) := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) dist _) (le_max_right _ _)
  have mvt := (convex_closedBall z₀ ‖z-z₀‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := h) (fun ζ hζ => (deriv_h ζ (by
      rw [mem_closedBall,dist_eq_norm] at hζ
      rw [mem_ball,dist_eq_norm]
      exact hζ.trans_lt (by simpa [dist_eq_norm] using hz))).hasFDerivWithinAt)
    bound (mem_closedBall_self (norm_nonneg _)) (by rw [mem_closedBall,dist_eq_norm])
  have h0 : h z₀=0 := by
    show X z₀-X z₀-coordinateRealPart ((z₀-z₀)^(m+1)•a)=0
    simp
  rw [h0,sub_zero] at mvt
  calc ‖X z-X z₀-coordinateRealPart ((z-z₀)^(m+1)•(((m:ℂ)+1)⁻¹•Ψ z₀))‖ = ‖h z‖ := rfl
    _ ≤ max L 0*‖z-z₀‖^(m+1)*‖z-z₀‖ := mvt
    _ = max L 0*‖z-z₀‖^(m+2) := by ring

/-- The branch-point normal form for a nonconstant weakly conformal harmonic
map on a connected domain. -/
theorem harmonic_conformal_branch_normal_form_of_nonconstant {X : ℂ → Fin 3 → ℝ} {U : Set ℂ}
    (openU : IsOpen U) (connected : IsPreconnected U)
    (harmonic : ∀ z∈U,∀ j,HarmonicAt (fun w => X w j) z)
    (conformal : ∀ z∈U,ConformalCoordinateDerivatives X z)
    (nonconstant : ∃ x∈U,∃ y∈U,X x≠X y) {z₀ : ℂ} (hz₀ : z₀∈U) :
    ∃ (m : ℕ) (Ψ : ℂ → Fin 3 → ℂ),AnalyticAt ℂ Ψ z₀ ∧ Ψ z₀≠0 ∧ ComplexNull (Ψ z₀) ∧
      (∀ᶠ z in 𝓝 z₀,immersionComplexCoefficient X z=(z-z₀)^m•Ψ z) ∧
      ∃ C : ℝ,∀ᶠ z in 𝓝 z₀,
        ‖X z-X z₀-coordinateRealPart ((z-z₀)^(m+1)•(((m:ℂ)+1)⁻¹•Ψ z₀))‖≤C*‖z-z₀‖^(m+2) := by
  have near : U∈𝓝 z₀ := openU.mem_nhds hz₀
  refine harmonic_conformal_branch_normal_form (Filter.mem_of_superset near fun z hz => harmonic z hz)
    (Filter.mem_of_superset near fun z hz => conformal z hz) ?_
  intro flat
  have analytic : AnalyticOnNhd ℂ (immersionComplexCoefficient X) U := fun z hz =>
    AnalyticAt.pi fun j => scalarComplexCoefficient_analyticAt (harmonic z hz j)
  have zero := analytic.eqOn_zero_of_preconnected_of_eventuallyEq_zero connected hz₀ flat
  obtain ⟨z,hz,ne⟩ := harmonic_nonconstant_has_nonzero_coefficient openU connected harmonic nonconstant
  exact ne (zero hz)

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.complexNull_of_smul
#print axioms TwoAxisHelicoid.nullRealDerivative_sub
#print axioms TwoAxisHelicoid.nullRealDerivative_norm_le
#print axioms TwoAxisHelicoid.harmonic_conformal_branch_normal_form
#print axioms TwoAxisHelicoid.harmonic_conformal_branch_normal_form_of_nonconstant
