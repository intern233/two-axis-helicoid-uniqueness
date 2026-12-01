import TwoAxisHelicoid.PaperModelMarking
import TwoAxisHelicoid.PaperStandardPosition
import TwoAxisHelicoid.PaperSphereMarking

/-! Explicit preservation of the map in the model marking and its
induced complex structure. The same parametrization is used for every
geometric, analytic and one-point-compactification assertion. -/

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Metric Topology Bornology Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace
set_option maxHeartbeats 1200000

local notation "modelA_facts" =>
  actual_global_conformal_harmonic_immersion certifiedClosedParameters.height_pos
    certifiedClosedParameters.abscissa_mem one_ne_zero certifiedClosedParameters.vertical_closed
    certifiedClosedParameters.horizontal_closed

def HasModelMarkingFor (M : Set E3) (Xg : ℂ → E3)
    (X : PuncturedPeriodTorus certifiedPeriodPair → E3) : Prop :=
  ∃ N : E3 → E3,
    ContinuousOn N M ∧ (∀ x ∈ M, ‖N x‖ = 1) ∧
    IsClosedEmbedding X ∧ range X = M ∧
    (∀ z (hz : z ∉ certifiedPeriodPair.lattice), X (torusPoint z hz) = Xg z) ∧
    (∀ z ∉ certifiedPeriodPair.lattice, ∃ D : ℂ →L[ℝ] E3, HasFDerivAt Xg D z ∧ D 1 ≠ 0 ∧
      ⟪D 1, D I⟫ = 0 ∧ ‖D 1‖ = ‖D I‖ ∧ ∃ c : ℝ, 0 < c ∧ cross3 (D 1) (D I) = c • N (Xg z)) ∧
    X onePt = 0 ∧
    (∀ z ∉ certifiedPeriodPair.lattice,
      (z + a0 ∉ certifiedPeriodPair.lattice → stereoGauss (N (Xg z)) = g1 z) ∧
      (z + a0 ∈ certifiedPeriodPair.lattice → N (Xg z) = e3)) ∧
    ∃ Xbar : PeriodTorus certifiedPeriodPair ≃ₜ OnePoint M, Xbar 0 = OnePoint.infty ∧
      ∀ (q : PuncturedPeriodTorus certifiedPeriodPair) (h : X q ∈ M),
        Xbar q.1 = ((⟨X q, h⟩ : M) : OnePoint M)

theorem model_marking_for (κ : ℝ) (hκ : κ≠0) :
    HasModelMarkingFor ((fun x : E3 => κ • x) '' paperM0)
      (fun z => κ • coordinateToEuclidean (X0global z)) (fun q => κ • paperX0 q) := by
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
  refine ⟨N, ?_, ?_, hX, hrange, hXg, ?_, ?_, ?_, ?_⟩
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
  · simp [h1]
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
#print axioms TwoAxisHelicoid.Paper.model_marking_for
