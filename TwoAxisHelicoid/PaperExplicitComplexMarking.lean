import TwoAxisHelicoid.PaperExplicitModelMarking

/-! Actual analytic marking with its underlying map retained explicitly. -/
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Metric Topology Bornology Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace
set_option maxHeartbeats 1200000

def HasComplexMarkingFor (M : Set E3) (Y : PuncturedPeriodTorus certifiedPeriodPair → E3) : Prop :=
  ∃ (N : E3 → E3) (S : ChartedSpace ℂ M), ContinuousOn N M ∧ (∀ x ∈ M, ‖N x‖ = 1) ∧
    IsComplexStructureOf M N S ∧
    letI := S
    ∃ X : PuncturedPeriodTorus certifiedPeriodPair ≃ₜ M,
      (∀ q,(X q : E3)=Y q) ∧
      ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω X ∧ ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω X.symm ∧
      ((X onePt : M) : E3) = 0 ∧
      (∀ z (hz : z ∉ certifiedPeriodPair.lattice),
        (z + a0 ∉ certifiedPeriodPair.lattice →
          stereoGauss (N ((X (torusPoint z hz) : M) : E3)) = g1 z) ∧
        (z + a0 ∈ certifiedPeriodPair.lattice → N ((X (torusPoint z hz) : M) : E3) = e3)) ∧
      ∃ T : ChartedSpace ℂ (OnePoint M),
        letI := T
        IsManifold 𝓘(ℂ, ℂ) ω (OnePoint M) ∧
        ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (OnePoint.some : M → OnePoint M) ∧
        ∃ Xbar : PeriodTorus certifiedPeriodPair ≃ₜ OnePoint M,
          ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω Xbar ∧ ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω Xbar.symm ∧
          Xbar 0 = OnePoint.infty ∧ ∀ q, Xbar q.1 = ((X q : M) : OnePoint M)

theorem complexMarkingFor_of_modelMarkingFor {M : Set E3} {Xg : ℂ → E3}
    {X : PuncturedPeriodTorus certifiedPeriodPair → E3} (h : HasModelMarkingFor M Xg X) :
    HasComplexMarkingFor M X := by
  obtain ⟨N, hNc, hN1, hemb, hrange, hXg, hD, h0, hG, -⟩ := h
  let X' : PuncturedPeriodTorus certifiedPeriodPair ≃ₜ M :=
    hemb.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hrange)
  have hX' (q : PuncturedPeriodTorus certifiedPeriodPair) : ((X' q : M) : E3) = X q := rfl
  let U : M ≃ₜ PuncturedPeriodTorus certifiedPeriodPair := X'.symm
  have hloc : IsLocalHomeomorph U := U.isOpenEmbedding.isLocalHomeomorph
  let S : ChartedSpace ℂ M := holomorphicCoverAtlas hloc
  let _ := S
  have hman : IsManifold 𝓘(ℂ, ℂ) ω M := holomorphicCoverAtlas_isManifold hloc
  have hld := holomorphicCoverAtlas_localDiffeomorph hloc
  have hUc : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω U := hld.contMDiff
  let Dm := hld.diffeomorphOfBijective U.bijective
  have hDm : (Dm.symm : PuncturedPeriodTorus certifiedPeriodPair → M) = X' := by
    funext q
    apply U.injective
    exact (Dm.apply_symm_apply q).trans (U.apply_symm_apply q).symm
  have hXc : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω X' := hDm ▸ Dm.symm.contMDiff
  obtain ⟨T, hT, H, hH0, hHc, hHi, hsome, hHx⟩ := punctured_biholomorphic_identification_fills U hUc
  have hproj (z : ℂ) (hz : periodTorusProjection certifiedPeriodPair z ≠ 0) :
      z ∉ certifiedPeriodPair.lattice := fun hl =>
    hz ((periodTorusProjection_eq_zero certifiedPeriodPair z).mpr hl)
  have charts : ∀ φ ∈ atlas ℂ M, ∀ w ∈ φ.target, ∃ D : ℂ →L[ℝ] E3,
      HasFDerivAt (fun w => ((φ.symm w : M) : E3)) D w ∧ D 1 ≠ 0 ∧ ⟪D 1, D I⟫ = 0 ∧
        ‖D 1‖ = ‖D I‖ ∧ ∃ c : ℝ, 0 < c ∧ cross3 (D 1) (D I) = c • N (φ.symm w) := by
    rintro _ ⟨d, c, hd, hc, rfl⟩
    have key : ∀ w ∈ (d.trans c).target, ∃ hw : w ∉ certifiedPeriodPair.lattice,
        (((d.trans c).symm w : M) : E3) = Xg w := by
      intro w hw
      have hw1 : w ∈ c.target := hw.1
      have hw2 : c.symm w ∈ d.target := hw.2
      have hcw := puncturedTorus_chart_symm hc hw1
      have hnz : w ∉ certifiedPeriodPair.lattice := hproj w (hcw ▸ (c.symm w).2)
      refine ⟨hnz, ?_⟩
      have e1 : d.symm (c.symm w) = X' (c.symm w) := by
        apply U.injective
        rw [show U (d.symm (c.symm w)) = d (d.symm (c.symm w)) from congrFun hd _,
          d.right_inv hw2]
        exact (U.apply_symm_apply _).symm
      have e2 : c.symm w = torusPoint w hnz := Subtype.ext hcw
      change ((d.symm (c.symm w) : M) : E3) = Xg w
      rw [e1, hX', e2, hXg]
    intro w hw
    obtain ⟨hnz, hkw⟩ := key w hw
    obtain ⟨D, hDf, hD1, hDo, hDn, c', hc', hcr⟩ := hD w hnz
    refine ⟨D, hDf.congr_of_eventuallyEq ?_, hD1, hDo, hDn, c', hc', by rw [hkw]; exact hcr⟩
    filter_upwards [(d.trans c).open_target.mem_nhds hw] with v hv
    exact (key v hv).2
  refine ⟨N, S, hNc, hN1, ⟨hman, charts⟩, X', hX', hXc, hUc, by rw [hX']; exact h0, fun z hz => ?_,
    T, hT, hsome, H.symm, hHi, hHc, ?_, fun q => ?_⟩
  · rw [hX', hXg]
    exact hG z hz
  · rw [← hH0, H.symm_apply_apply]
  · apply H.injective
    rw [H.apply_symm_apply, hHx]
    exact congrArg Subtype.val (X'.symm_apply_apply q).symm

theorem scaled_model_complex_marking_for (κ : ℝ) (hκ : κ≠0) :
    HasComplexMarkingFor ((fun x : E3 => κ • x) '' paperM0) (fun q => κ • paperX0 q) :=
  complexMarkingFor_of_modelMarkingFor (model_marking_for κ hκ)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.complexMarkingFor_of_modelMarkingFor
#print axioms TwoAxisHelicoid.Paper.scaled_model_complex_marking_for
