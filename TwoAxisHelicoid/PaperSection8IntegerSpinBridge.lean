import TwoAxisHelicoid.PaperGeometricIntegerSpin
import TwoAxisHelicoid.PaperLemma83
import TwoAxisHelicoid.PaperMultiplierSpinStructure
import TwoAxisHelicoid.PaperInducedAtlasHarmonic
import TwoAxisHelicoid.PaperSpinorBundleSection
import TwoAxisHelicoid.WeierstrassSpinors

/-!
# Definition-Proposition 8.5(2)–(3) Full Geometric & Literal Induced-Spin Bridge

This module closes the two remaining faithfulness gaps in Section 8 of `reference/main_sysv2.tex`
(Definition-Proposition 8.5 (`defprop:spinor`)):

* **Definition-Proposition 8.5(2)** (`paper_defprop_8_5_part_2`): under all conditions of Set-up 6.9
  (`setup:normal`) for arbitrary `t > 0`, `a ∈ (0, 1)`, `c ≠ 0`, `m : ℤ`, proves the literal
  geometric Weierstrass-spinor cotangent-form equality away from the Gauss divisor
  `g dh = c σ_t(a)⁻² ψ_m(z)² dz = c σ_t(a)⁻² μ_m([z, ψ_m(z)])` on the regular locus. The global differential extends across the divisor by
  `harmonic_integer_data_has_spinor_differential`.
* **Definition-Proposition 8.5(3) (Sentence 4)** (`paper_defprop_8_5_part_3_induced_iso`): for
  **arbitrary** `(M, N, S, t, a, c, m, X, Xg)` in Set-up 6.9 (no `m = 1` specialization!),
  proves that `ι_M ∘ X : 𝕋_t \ {0} → ℝ³` is a conformal immersion whose canonical induced spin
  structure `𝓢_{ι_M ∘ X}` (`InducedSpinFiber`) is smoothly spin-isomorphic
  (`SurfaceSpinIsomorphic`) to `𝓢_m|_{𝕋_t \ {0}}` (`OpenSubsetSpinFiber` of
  `(analyticMultiplierBundleCore (rhombicPeriodPair t ht) (latticeSpinParity _ m)).Fiber`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle Matrix
open scoped Topology ContDiff Manifold Bundle RealInnerProductSpace ComplexConjugate
set_option maxHeartbeats 2400000

private theorem sec8_multiplierSpinCotangentMap_isSurfaceSpinSquare
    (L : PeriodPair) (χ : L.lattice →+ ZMod 2) :
    letI : ∀ b, Module ℝ ((analyticMultiplierBundleCore L χ).Fiber b) :=
      fun _ => inferInstanceAs (Module ℝ ℂ)
    letI : VectorBundle ℝ ℂ (analyticMultiplierBundleCore L χ).Fiber :=
      complexVectorBundleReal (analyticMultiplierBundleCore L χ).Fiber
    letI : ContMDiffVectorBundle ∞ ℂ (analyticMultiplierBundleCore L χ).Fiber 𝓘(ℝ,ℂ) :=
      complexAnalyticVectorBundleReal (analyticMultiplierBundleCore L χ).Fiber
    IsSurfaceSpinSquare (analyticMultiplierBundleCore L χ).Fiber
      (multiplierSpinCotangentMap L χ) := by
  obtain ⟨_, hsm, hsurj, hbase, hhom⟩ := multiplier_line_spin_structure L χ
  refine ⟨hbase, fun b a v => ?_, hsurj, hsm⟩
  exact hhom b v a

/-- Local copy of `isConformalSurfaceImmersion_of_isComplexStructureOf` (without pulling in
`PaperCapParity`), showing that the inclusion `ι_M : M → ℝ³` of an embedded minimal punctured
torus equipped with its induced complex structure is a smooth conformal immersion. -/
private theorem sec8_isConformalSurfaceImmersion_of_isComplexStructureOf {M : Set E3}
    (hM : IsEmbeddedMinimalPuncturedTorus M) {N : E3 → E3}
    {S : ChartedSpace ℂ M} (hS : IsComplexStructureOf M N S)
    (hNc : ContinuousOn N M) (hNu : ∀ x ∈ M, ‖N x‖ = 1) :
    letI := S
    IsConformalSurfaceImmersion (fun x : M => WithLp.ofLp (x : E3)) := by
  let _ := S
  let _ := hS.1
  refine ⟨fun q => (paper_induced_atlas_harmonic hM hS hNc hNu (chartAt ℂ q) (chart_mem_atlas ℂ q)).1,
    fun q z hz => ?_⟩
  obtain ⟨D, hD, _, horth, hlen, _, _, _⟩ := hS.2 (chartAt ℂ q) (chart_mem_atlas ℂ q) z hz
  have hdC : HasFDerivAt ((fun x : M => WithLp.ofLp (x : E3)) ∘ (chartAt ℂ q).symm)
      (surfaceCartesianEquiv.toContinuousLinearMap.comp D) z :=
    surfaceCartesianEquiv.hasFDerivAt.comp z hD
  have hfj (j : Fin 3) (v : ℂ) :
      fderiv ℝ (fun w => ((fun x : M => WithLp.ofLp (x : E3)) ∘ (chartAt ℂ q).symm) w j) z v = (D v) j := by
    have hp := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j).hasFDerivAt).comp z hdC
    change fderiv ℝ ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j) ∘
      ((fun x : M => WithLp.ofLp (x : E3)) ∘ (chartAt ℂ q).symm)) z v = (D v) j
    rw [hp.fderiv]
    rfl
  unfold ConformalCoordinateDerivatives
  simp only [hfj]
  have hsq : ‖D 1‖ ^ 2 = ‖D I‖ ^ 2 := by rw [hlen]
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq] at hsq
  rw [EuclideanSpace.inner_eq_star_dotProduct] at horth
  simp only [star_trivial, dotProduct, Fin.sum_univ_three] at hsq horth ⊢
  constructor
  · exact hsq
  · linarith

/-- **Definition-Proposition 8.5(2) (`defprop:spinor(2)`)**: under all conditions of Set-up 6.9
for arbitrary `t > 0`, `a ∈ (0, 1)`, `c : ℝ`, `m : ℤ`, proves both the geometric Weierstrass
equality `g(z) dh_z(v) = c σ_t(a)⁻² ψ_m(z)² v` and its cotangent-bundle identification with
`c σ_t(a)⁻² μ_m([z, ψ_m(z)])` for `z ∉ gaussLogPoleSet (rhombicPeriodPair t ht) a`. -/
theorem paper_defprop_8_5_part_2
    {N : E3 → E3}
    {t a c : ℝ} (ht : 0 < t) (ha : a ∈ Ioo (0 : ℝ) 1) (m : ℤ)
    (Xg : ℂ → Fin 3 → ℝ)
    (height : ∀ z ∉ (rhombicPeriodPair t ht).lattice, ∀ v : ℂ,
      paperHeightDifferentialAmbient (N (coordinateToEuclidean (Xg z)))
        (fderiv ℝ (coordinateToEuclidean ∘ Xg) z v) =
        I * (c : ℂ) * ((rhombicPeriodPair t ht).weierstrassP z -
          (((Real.pi / t : ℝ) : ℂ) - thetaZeta t 1)) * v)
    (root : (rhombicPeriodPair t ht).weierstrassP (a : ℂ) =
      (((Real.pi / t : ℝ) : ℂ) - thetaZeta t 1))
    (gauss : ∀ z ∉ gaussLogPoleSet (rhombicPeriodPair t ht) a,
      stereoGauss (N (coordinateToEuclidean (Xg z))) = thetaGauss t a m z)
    {z : ℂ} (hz : z ∉ gaussLogPoleSet (rhombicPeriodPair t ht) a) (v : ℂ) :
    stereoGauss (N (coordinateToEuclidean (Xg z))) *
        paperHeightDifferentialAmbient (N (coordinateToEuclidean (Xg z)))
          (fderiv ℝ (coordinateToEuclidean ∘ Xg) z v) =
      (c : ℂ) * (thetaSigma t a)⁻¹ ^ 2 * (thetaSpinor t a m z) ^ 2 * v ∧
    ((c : ℂ) * (thetaSigma t a)⁻¹ ^ 2) *
      (multiplierSpinCotangentMap (rhombicPeriodPair t ht)
        (latticeSpinParity (rhombicPeriodPair t ht) m)
        (thetaSpinorSectionMap ht a m (periodTorusProjection (rhombicPeriodPair t ht) z))).2
        (mfderiv 𝓘(ℂ) 𝓘(ℂ) (periodTorusProjection (rhombicPeriodPair t ht)) z v) =
      stereoGauss (N (coordinateToEuclidean (Xg z))) *
        paperHeightDifferentialAmbient (N (coordinateToEuclidean (Xg z)))
          (fderiv ℝ (coordinateToEuclidean ∘ Xg) z v) := by
  have hz' := (not_mem_gaussLogPoleSet (rhombicPeriodPair t ht) a z).mp hz
  have haL : (a : ℂ) ∉ (rhombicPeriodPair t ht).lattice :=
    real_not_mem_rhombic_lattice_of_pos ht ha.1 (by linarith [ha.2])
  have hσa : thetaSigma t a ≠ 0 := mt (thetaSigma_zero_iff_lattice_of_pos ht ht a).mp haL
  have hsp : thetaSpinor t (-a) (-m) z ≠ 0 := by
    apply mt (thetaSpinor_zero_iff ht (-m) hz'.1).mp
    simpa only [Complex.ofReal_neg, sub_neg_eq_add] using hz'.2.2
  have hprod := thetaSpinor_pair_product ht m haL hz'.1
  have hwp : (rhombicPeriodPair t ht).weierstrassP z - (rhombicPeriodPair t ht).weierstrassP a =
      -(thetaSpinor t a m z * thetaSpinor t (-a) (-m) z) / thetaSigma t a ^ 2 := by
    apply eq_div_of_mul_eq (pow_ne_zero 2 hσa)
    linear_combination hprod
  have hscalar : thetaGauss t a m z *
        (I * (c : ℂ) * ((rhombicPeriodPair t ht).weierstrassP z -
          (rhombicPeriodPair t ht).weierstrassP a)) =
      (c : ℂ) * (thetaSigma t a)⁻¹ ^ 2 * (thetaSpinor t a m z) ^ 2 := by
    rw [thetaGauss_eq_spinor_ratio ht m hz'.1 hz'.2.2, hwp]
    field_simp [hσa, hsp]
    ring_nf
    simp [I_sq]
  have h1 : stereoGauss (N (coordinateToEuclidean (Xg z))) *
        paperHeightDifferentialAmbient (N (coordinateToEuclidean (Xg z)))
          (fderiv ℝ (coordinateToEuclidean ∘ Xg) z v) =
      (c : ℂ) * (thetaSigma t a)⁻¹ ^ 2 * (thetaSpinor t a m z) ^ 2 * v := by
    rw [gauss z hz, height z hz'.1 v, ← root, ← mul_assoc, hscalar]
  refine ⟨h1, ?_⟩
  rw [h1, thetaSpinorSectionMap_square ht a m z v]
  ring

/-- **Definition-Proposition 8.5(3) (Sentence 4, General Arbitrary `m : ℤ`)**:
under all conditions of Set-up 6.9 (`setup:normal`) for **any** `t > 0`, `a ∈ (0, 1)`, `c ≠ 0`,
and **any** integer branch `m : ℤ`, the conformal immersion `ι_M ∘ X : 𝕋_t \ {0} → ℝ³` has
canonical induced spin structure `𝓢_{ι_M ∘ X}` smoothly isomorphic (`SurfaceSpinIsomorphic`) to
the restriction `𝓢_m|_{𝕋_t \ {0}}` of the holomorphic multiplier spin structure `𝓢_m`. -/
theorem paper_defprop_8_5_part_3_induced_iso {M : Set E3}
    (hM : IsEmbeddedMinimalPuncturedTorus M) {N : E3 → E3}
    {S : ChartedSpace ℂ M} (hS : IsComplexStructureOf M N S)
    (normal : ContinuousOn N M) (unit : ∀ x ∈ M, ‖N x‖ = 1)
    {t a c : ℝ} (ht : 0 < t) (ha : a ∈ Ioo (0 : ℝ) 1) (hc : c ≠ 0) (m : ℤ) :
    letI := S
    ∀ (X : PuncturedPeriodTorus (rhombicPeriodPair t ht) ≃ₜ M),
      ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω X → ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω X.symm →
      ∀ (Xg : ℂ → Fin 3 → ℝ),
        (∀ z, ∀ hz : z ∉ (rhombicPeriodPair t ht).lattice,
          WithLp.ofLp (X ⟨periodTorusProjection (rhombicPeriodPair t ht) z,
            fun h => hz ((periodTorusProjection_eq_zero _ z).mp h)⟩ : E3) = Xg z) →
        (∀ z ∉ (rhombicPeriodPair t ht).lattice, Xg (-z) = ![-Xg z 0, Xg z 1, -Xg z 2]) →
        (∀ z ∉ (rhombicPeriodPair t ht).lattice, Xg (conj z) = ![Xg z 0, -Xg z 1, -Xg z 2]) →
        (∀ z ∉ (rhombicPeriodPair t ht).lattice, ∀ v : ℂ,
          paperHeightDifferentialAmbient (N (coordinateToEuclidean (Xg z)))
            (fderiv ℝ (coordinateToEuclidean ∘ Xg) z v) =
            I * (c : ℂ) * ((rhombicPeriodPair t ht).weierstrassP z -
              (((Real.pi / t : ℝ) : ℂ) - thetaZeta t 1)) * v) →
        (rhombicPeriodPair t ht).weierstrassP (a : ℂ) = (((Real.pi / t : ℝ) : ℂ) - thetaZeta t 1) →
        (∀ z ∉ gaussLogPoleSet (rhombicPeriodPair t ht) a,
          stereoGauss (N (coordinateToEuclidean (Xg z))) = thetaGauss t a m z) →
        let L := rhombicPeriodPair t ht
        let χ := latticeSpinParity L m
        let X_map : (puncturedPeriodTorusOpen L) → Fin 3 → ℝ :=
          fun q => WithLp.ofLp (X q : E3)
        ∃ hX_conf : IsConformalSurfaceImmersion X_map,
          SurfaceSpinIsomorphic
            (InducedSpinFiber X_map hX_conf)
            (OpenSubsetSpinFiber (puncturedPeriodTorusOpen L)
              (analyticMultiplierBundleCore L χ).Fiber)
            (inducedSpinSquare X_map hX_conf)
            (openSubsetSpinSquare (puncturedPeriodTorusOpen L)
              (analyticMultiplierBundleCore L χ).Fiber
              (multiplierSpinCotangentMap L χ)) := by
  let _ := S
  let _ := hS.1
  intro X hX_hol hX_ihol Xg hcover hneg hconj hheight hroot hgauss L χ X_map
  let _ : ∀ b, Module ℝ ((analyticMultiplierBundleCore L χ).Fiber b) :=
    fun _ => inferInstanceAs (Module ℝ ℂ)
  let _ : ∀ b, IsScalarTower ℝ ℂ ((analyticMultiplierBundleCore L χ).Fiber b) :=
    fun _ => inferInstanceAs (IsScalarTower ℝ ℂ ℂ)
  let _ : VectorBundle ℝ ℂ (analyticMultiplierBundleCore L χ).Fiber :=
    complexVectorBundleReal (analyticMultiplierBundleCore L χ).Fiber
  let _ : ContMDiffVectorBundle ∞ ℂ (analyticMultiplierBundleCore L χ).Fiber 𝓘(ℝ,ℂ) :=
    complexAnalyticVectorBundleReal (analyticMultiplierBundleCore L χ).Fiber
  let X_bihol : (puncturedPeriodTorusOpen L) ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ M :=
    { toEquiv := X.toEquiv
      contMDiff_toFun := hX_hol
      contMDiff_invFun := hX_ihol }
  have hιM : IsConformalSurfaceImmersion (fun x : M => WithLp.ofLp (x : E3)) :=
    sec8_isConformalSurfaceImmersion_of_isComplexStructureOf hM hS normal unit
  have hX_eq : (fun x : M => WithLp.ofLp (x : E3)) ∘ X_bihol = X_map := rfl
  have hX_conf : IsConformalSurfaceImmersion X_map := by
    rw [← hX_eq]
    exact conformalSurfaceImmersion_comp_biholomorphic X_bihol hιM
  refine ⟨hX_conf, ?_⟩
  obtain ⟨C, _, _, hlift_plane⟩ :=
    paper_geometric_integer_spin_exists hM hS normal unit ht ha hc m
      X hX_hol hX_ihol Xg hcover hneg hconj hheight hroot hgauss
  have hsq_mult : IsSurfaceSpinSquare
      (OpenSubsetSpinFiber (puncturedPeriodTorusOpen L) (analyticMultiplierBundleCore L χ).Fiber)
      (openSubsetSpinSquare (puncturedPeriodTorusOpen L) (analyticMultiplierBundleCore L χ).Fiber
        (multiplierSpinCotangentMap L χ)) :=
    openSubsetSpinSquare_isSurfaceSpinSquare (puncturedPeriodTorusOpen L)
      (analyticMultiplierBundleCore L χ).Fiber (multiplierSpinCotangentMap L χ)
      (sec8_multiplierSpinCotangentMap_isSurfaceSpinSquare L χ)
  let T : Fin 2 → ∀ q : puncturedPeriodTorusOpen L,
      OpenSubsetSpinFiber (puncturedPeriodTorusOpen L) (analyticMultiplierBundleCore L χ).Fiber q :=
    paperPuncturedSpinorPair ht a m C
  have hT_sm (i : Fin 2) : ContMDiff 𝓘(ℝ,ℂ) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) ∞
      (fun q : puncturedPeriodTorusOpen L =>
        (⟨q, T i q⟩ : Bundle.TotalSpace ℂ
          (OpenSubsetSpinFiber (puncturedPeriodTorusOpen L) (analyticMultiplierBundleCore L χ).Fiber))) :=
    paperPuncturedSpinorPair_smooth ht a m C i
  refine paper_definition_8_1_part_6_unique hX_conf
    (OpenSubsetSpinFiber (puncturedPeriodTorusOpen L) (analyticMultiplierBundleCore L χ).Fiber)
    (openSubsetSpinSquare (puncturedPeriodTorusOpen L) (analyticMultiplierBundleCore L χ).Fiber
      (multiplierSpinCotangentMap L χ))
    hsq_mult T hT_sm (fun q => ?_)
  obtain ⟨z, hz⟩ := Quotient.exists_rep q.1
  have hzL : z ∉ L.lattice := fun h =>
    q.2 (hz.symm.trans ((periodTorusProjection_eq_zero L z).mpr h))
  let q0 : puncturedPeriodTorusOpen L :=
    ⟨periodTorusProjection L z, fun h => hzL ((periodTorusProjection_eq_zero L z).mp h)⟩
  have hq : q = q0 := Subtype.ext hz.symm
  rw [hq]
  funext j
  have hOpenL : IsOpen (L.lattice : Set ℂ)ᶜ := L.isClosed_lattice.isOpen_compl
  let U_L : TopologicalSpace.Opens ℂ := ⟨(L.lattice : Set ℂ)ᶜ, hOpenL⟩
  let π_open : U_L → puncturedPeriodTorusOpen L :=
    fun w => ⟨periodTorusProjection L w.1, fun h => w.2 ((periodTorusProjection_eq_zero L w.1).mp h)⟩
  have hπ_hol : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω π_open := by
    have hcomp : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (fun w : U_L => (π_open w).1) :=
      (periodTorusProjection_contMDiff L).comp (contMDiff_subtype_val (U := U_L))
    intro w
    rw [contMDiffAt_iff]
    refine ⟨(hcomp.continuous.subtype_mk (fun y => (π_open y).2)).continuousAt, ?_⟩
    exact (contMDiffAt_iff.mp (hcomp w)).2
  let w0 : U_L := ⟨z, hzL⟩
  have hπ_md : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) π_open w0 := hπ_hol.mdifferentiable (by simp) w0
  have hval_π : (Subtype.val : puncturedPeriodTorusOpen L → PeriodTorus L) ∘ π_open =
      periodTorusProjection L ∘ (Subtype.val : U_L → ℂ) := rfl
  have hmf_proj : mfderiv 𝓘(ℂ) 𝓘(ℂ) (periodTorusProjection L) z = ContinuousLinearMap.id ℂ ℂ := by
    let e := chartAt ℂ (periodTorusProjection L z)
    have hmd := (periodTorusProjection_contMDiff L).mdifferentiable (by simp) z
    have hcont : ContinuousAt (fun w => e (periodTorusProjection L w) - w) z :=
      ((e.continuousAt (mem_chart_source ℂ _)).comp (periodTorusProjection_contMDiff L).continuous.continuousAt).sub
        continuous_id.continuousAt
    have hmem : ∀ᶠ w in 𝓝 z, e (periodTorusProjection L w) - w ∈ L.lattice := by
      filter_upwards [((periodTorusProjection_contMDiff L).continuous.continuousAt.preimage_mem_nhds
        (e.open_source.mem_nhds (mem_chart_source ℂ _)))] with w hw
      have hw' : periodTorusProjection L w ∈ e.source := hw
      have hL : e.symm (e (periodTorusProjection L w)) = periodTorusProjection L w := e.left_inv hw'
      rw [periodTorus_chart_symm_eq_projection L (periodTorusProjection L z)] at hL
      exact (periodTorusProjection_eq_iff L w _).mp hL.symm
    have hconst : ∀ᶠ w in 𝓝 z,
        e (periodTorusProjection L w) - w = e (periodTorusProjection L z) - z := by
      have hz_mem : e (periodTorusProjection L z) - z ∈ L.lattice := hmem.self_of_nhds
      obtain ⟨U, hU_open, hU_eq⟩ := isOpen_induced_iff.mp
        (isOpen_discrete ({⟨e (periodTorusProjection L z) - z, hz_mem⟩} : Set L.lattice))
      have hU_mem : e (periodTorusProjection L z) - z ∈ U := by
        have : (⟨e (periodTorusProjection L z) - z, hz_mem⟩ : L.lattice) ∈ Subtype.val ⁻¹' U := by
          rw [hU_eq]; rfl
        exact this
      filter_upwards [hmem, hcont.eventually (hU_open.mem_nhds hU_mem)] with w hwm hwU
      have hpt : (⟨e (periodTorusProjection L w) - w, hwm⟩ : L.lattice) ∈ Subtype.val ⁻¹' U := hwU
      rw [hU_eq] at hpt
      exact congrArg Subtype.val hpt
    let c₀ : ℂ := e (periodTorusProjection L z) - z
    have hev : writtenInExtChartAt 𝓘(ℂ) 𝓘(ℂ) z (periodTorusProjection L) =ᶠ[𝓝 z] (fun w => w + c₀) := by
      filter_upwards [hconst] with w hw
      change e (periodTorusProjection L w) = w + c₀
      dsimp only [c₀]
      linear_combination hw
    simp only [mfderiv, hmd, ↓reduceIte, mfld_simps, fderivWithin_univ]
    change fderiv ℂ (writtenInExtChartAt 𝓘(ℂ) 𝓘(ℂ) z (periodTorusProjection L)) z =
      ContinuousLinearMap.id ℂ ℂ
    rw [hev.fderiv_eq]
    have hd : HasFDerivAt (fun w : ℂ => w + c₀) (ContinuousLinearMap.id ℂ ℂ) z :=
      (hasFDerivAt_id z).add_const c₀
    exact hd.fderiv
  have hmf_π : mfderiv 𝓘(ℂ) 𝓘(ℂ) π_open w0 = ContinuousLinearMap.id ℂ ℂ := by
    have h1 := mfderiv_comp w0
      ((contMDiff_subtype_val (U := puncturedPeriodTorusOpen L) (n := ω)).mdifferentiable (by simp) (π_open w0))
      hπ_md
    have h2 := mfderiv_comp w0
      ((periodTorusProjection_contMDiff L).mdifferentiable (by simp) z)
      ((contMDiff_subtype_val (U := U_L) (n := ω)).mdifferentiable (by simp) w0)
    rw [hval_π] at h1
    apply ContinuousLinearMap.ext
    intro (u : ℂ)
    have heq := congrArg (fun f : ℂ →L[ℂ] ℂ => f u) (h1.symm.trans h2)
    change (mfderiv 𝓘(ℂ) 𝓘(ℂ) (Subtype.val : puncturedPeriodTorusOpen L → PeriodTorus L) q0)
        ((mfderiv 𝓘(ℂ) 𝓘(ℂ) π_open w0) u) =
      (mfderiv 𝓘(ℂ) 𝓘(ℂ) (periodTorusProjection L) z)
        ((mfderiv 𝓘(ℂ) 𝓘(ℂ) (Subtype.val : U_L → ℂ) w0) u) at heq
    rw [mfderiv_openSubset_val (puncturedPeriodTorusOpen L) q0,
      mfderiv_openSubset_val U_L w0, hmf_proj] at heq
    exact heq
  apply ContinuousLinearMap.ext
  intro (v : ℂ)
  have hpull := surfacePartialX_holomorphic_pullback π_open X_map w0 hπ_md
    (conformalSurfaceMap_mdifferentiable hX_conf q0) j
  have hXcomp : (X_map ∘ π_open) = Xg ∘ (Subtype.val : U_L → ℂ) := by
    funext w
    exact hcover w.1 w.2
  have hXg_diff : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) Xg z := by
    have hπ_real : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) π_open w0 :=
      (complex_contMDiff_real hπ_hol).mdifferentiable (by simp) w0
    have hcomp_md : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) (X_map ∘ π_open) w0 :=
      (conformalSurfaceMap_mdifferentiable hX_conf q0).comp w0 hπ_real
    rw [hXcomp] at hcomp_md
    have hcw0 : chartAt ℂ w0 w0 = z := rfl
    have hzt : z ∈ (chartAt ℂ w0).target := by
      rw [← hcw0]; exact (chartAt ℂ w0).map_source (mem_chart_source ℂ w0)
    have hsymm_md : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (chartAt ℂ w0).symm z := by
      have hhol_s : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (chartAt ℂ w0).symm z :=
        (contMDiffOn_chart_symm (I := 𝓘(ℂ)) (n := ω) (x := w0) z hzt).contMDiffAt
          ((chartAt ℂ w0).open_target.mem_nhds hzt)
      obtain ⟨hc, hd⟩ := contMDiffAt_iff.mp hhol_s
      have hreal_s : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ω (chartAt ℂ w0).symm z :=
        contMDiffAt_iff.mpr ⟨hc, hd.restrict_scalars ℝ⟩
      exact hreal_s.mdifferentiableAt (by simp)
    have hsymm_z : (chartAt ℂ w0).symm z = w0 := by
      rw [← hcw0]; exact (chartAt ℂ w0).left_inv (mem_chart_source ℂ w0)
    have hcomp2 : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ)
        ((Xg ∘ (Subtype.val : U_L → ℂ)) ∘ (chartAt ℂ w0).symm) z := by
      rw [← hsymm_z] at hcomp_md
      exact hcomp_md.comp z hsymm_md
    have hev : Xg =ᶠ[𝓝 z] ((Xg ∘ (Subtype.val : U_L → ℂ)) ∘ (chartAt ℂ w0).symm) := by
      filter_upwards [(chartAt ℂ w0).open_target.mem_nhds hzt] with y hy
      change Xg y = Xg ((chartAt ℂ w0).symm y : ℂ)
      have hsym : ((chartAt ℂ w0).symm y : ℂ) = (chartAt ℂ z).symm y :=
        ((chartAt ℂ z).subtypeRestr_symm_eqOn ⟨w0⟩ hy).symm
      rw [hsym]
      rfl
    exact hcomp2.congr_of_eventuallyEq hev
  have hpull_eq : surfacePartialX (X_map ∘ π_open) w0 j v = surfacePartialX Xg z j v := by
    rw [hXcomp]
    have h1 := surfacePartialX_holomorphic_pullback
      (Subtype.val : U_L → ℂ) Xg w0
      ((contMDiff_subtype_val (U := U_L) (n := ω)).mdifferentiable (by simp) w0)
      hXg_diff j
    have h1v := congrArg (fun f : ℂ →L[ℂ] ℂ => f v) h1
    change surfacePartialX (Xg ∘ Subtype.val) w0 j v =
      surfacePartialX Xg z j ((mfderiv 𝓘(ℂ) 𝓘(ℂ) (Subtype.val : U_L → ℂ) w0) v) at h1v
    rw [mfderiv_openSubset_val U_L w0] at h1v
    exact h1v
  have hL : puncturedCotangentPairForm L (PuncturedMultiplierFiber L χ)
      (puncturedMultiplierCotangentMap L χ) q0 (fun i => T i q0) j v =
      paperPartialX Xg z v j := by
    have h0 := hlift_plane z hzL v j
    change puncturedCotangentPairForm L (PuncturedMultiplierFiber L χ)
        (puncturedMultiplierCotangentMap L χ) q0 (fun i => T i q0) j
        ((mfderiv 𝓘(ℂ) 𝓘(ℂ) (periodTorusProjection L) z) v) = paperPartialX Xg z v j at h0
    rw [hmf_proj] at h0
    exact h0
  have hR : surfacePartialX X_map q0 j v = paperPartialX Xg z v j := by
    have hp := congrArg (fun f : ℂ →L[ℂ] ℂ => f v) hpull
    change surfacePartialX (X_map ∘ π_open) w0 j v =
      surfacePartialX X_map q0 j ((mfderiv 𝓘(ℂ) 𝓘(ℂ) π_open w0) v) at hp
    rw [hpull_eq, surfacePartialX_plane, hmf_π] at hp
    exact hp.symm
  have hsq_eq (w : OpenSubsetSpinFiber (puncturedPeriodTorusOpen L) (analyticMultiplierBundleCore L χ).Fiber q0) :
      spinSquareFiber (openSubsetSpinSquare (puncturedPeriodTorusOpen L)
        (analyticMultiplierBundleCore L χ).Fiber (multiplierSpinCotangentMap L χ))
        q0 w =
      (show ℂ →L[ℂ] ℂ from (puncturedMultiplierCotangentMap L χ ⟨q0, w⟩).1.2) := by
    apply ContinuousLinearMap.ext; intro s
    change (show ℂ →L[ℂ] ℂ from (multiplierSpinCotangentMap L χ ⟨q0.1, w⟩).2)
      ((mfderiv 𝓘(ℂ) 𝓘(ℂ) (Subtype.val : puncturedPeriodTorusOpen L → PeriodTorus L) q0) s) =
      (show ℂ →L[ℂ] ℂ from (multiplierSpinCotangentMap L χ ⟨q0.1, w⟩).2) s
    rw [mfderiv_openSubset_val (puncturedPeriodTorusOpen L) q0]
    rfl
  have hpair_eq :
      cotangentPairForm (OpenSubsetSpinFiber (puncturedPeriodTorusOpen L) (analyticMultiplierBundleCore L χ).Fiber)
        (spinSquareFiber (openSubsetSpinSquare (puncturedPeriodTorusOpen L)
          (analyticMultiplierBundleCore L χ).Fiber (multiplierSpinCotangentMap L χ)))
        q0 (fun i => T i q0) j v =
      puncturedCotangentPairForm L (PuncturedMultiplierFiber L χ)
        (puncturedMultiplierCotangentMap L χ) q0 (fun i => T i q0) j v := by
    fin_cases j <;> simp only [cotangentPairForm, puncturedCotangentPairForm, hsq_eq] <;> rfl
  exact hpair_eq.trans (hL.trans hR.symm)

/-- Definition-Proposition 8.5(2) on the entire punctured torus in Set-up 6.9. The
actual immersion coefficient `-(Phi_1 + i Phi_2)` gives a holomorphic continuation of
the finite stereographic product `g dh`. Its evaluation, including at both height zeros,
agrees with the scaled square of the descended theta spinor. -/
theorem paper_defprop_8_5_part_2_global {M : Set E3}
    (hM : IsEmbeddedMinimalPuncturedTorus M) {N : E3 → E3}
    {S : ChartedSpace ℂ M} (hS : IsComplexStructureOf M N S)
    (normal : ContinuousOn N M) (unit : ∀ x∈M,‖N x‖=1)
    {t a c : ℝ} (ht : 0<t) (ha : a∈Ioo (0:ℝ) 1) (hc : c≠0) (m : ℤ) :
    letI:=S
    ∀ X : PuncturedPeriodTorus (rhombicPeriodPair t ht) ≃ₜ M,
    ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω X → ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω X.symm →
    ∀ Xg : ℂ → Fin 3 → ℝ,
    (∀ z,∀ hz : z∉(rhombicPeriodPair t ht).lattice,
      WithLp.ofLp (X ⟨periodTorusProjection (rhombicPeriodPair t ht) z,
        fun h => hz ((periodTorusProjection_eq_zero _ z).mp h)⟩:E3)=Xg z) →
    (∀ z∉(rhombicPeriodPair t ht).lattice,Xg (-z)=![-Xg z 0,Xg z 1,-Xg z 2]) →
    (∀ z∉(rhombicPeriodPair t ht).lattice,Xg (conj z)=![Xg z 0,-Xg z 1,-Xg z 2]) →
    (∀ z∉(rhombicPeriodPair t ht).lattice,∀ v : ℂ,
      paperHeightDifferentialAmbient (N (coordinateToEuclidean (Xg z)))
        (fderiv ℝ (coordinateToEuclidean ∘ Xg) z v)=
        I*(c:ℂ)*((rhombicPeriodPair t ht).weierstrassP z-
          (((Real.pi/t:ℝ):ℂ)-thetaZeta t 1))*v) →
    (rhombicPeriodPair t ht).weierstrassP (a:ℂ)=(((Real.pi/t:ℝ):ℂ)-thetaZeta t 1) →
    (∀ z∉gaussLogPoleSet (rhombicPeriodPair t ht) a,
      stereoGauss (N (coordinateToEuclidean (Xg z)))=thetaGauss t a m z) →
    let L := rhombicPeriodPair t ht
    let G := fun z : ℂ => -(puncturedImmersionCoefficient L Xg z 0 +
      I * puncturedImmersionCoefficient L Xg z 1)
    (∀ z ∉ L.lattice, AnalyticAt ℂ G z ∧ ∀ v : ℂ,
      G z * v = (c : ℂ) * (thetaSigma t a)⁻¹ ^ 2 * thetaSpinor t a m z ^ 2 * v ∧
      G z * v = ((c : ℂ) * (thetaSigma t a)⁻¹ ^ 2) *
        (multiplierSpinCotangentMap L (latticeSpinParity L m)
          (thetaSpinorSectionMap ht a m (periodTorusProjection L z))).2
            (mfderiv 𝓘(ℂ) 𝓘(ℂ) (periodTorusProjection L) z v)) ∧
    (∀ z ∉ gaussLogPoleSet L a, ∀ v : ℂ, G z * v =
      stereoGauss (N (coordinateToEuclidean (Xg z))) *
        paperHeightDifferentialAmbient (N (coordinateToEuclidean (Xg z)))
          (fderiv ℝ (coordinateToEuclidean ∘ Xg) z v)) := by
  let _ := S
  let _ := hS.1
  intro X hX hi Xg cover neg conjugation height root gauss
  let L := rhombicPeriodPair t ht
  let G := fun z : ℂ => -(puncturedImmersionCoefficient L Xg z 0 +
    I * puncturedImmersionCoefficient L Xg z 1)
  obtain ⟨imm, hh, hg⟩ := paper_geometric_integer_differential_data hM hS normal unit ht ha hc m
    X hX hi Xg cover neg conjugation height root gauss
  have haL : (a : ℂ) ∉ L.lattice :=
    real_not_mem_rhombic_lattice_of_pos ht ha.1 (by linarith [ha.2])
  obtain ⟨C, _, hC⟩ := exists_spinor_normalizing_constant ht haL hc
  have hn := imm.null_differential (fun _ hz => rhombic_conj_mem ht hz)
  have he := null_coefficients_eq_spinorCoordinateData ht ha hc m hC hn.null
    (fun _ hz j => puncturedImmersionCoefficient_analyticAt imm hz j) hh hg
  have hσ : thetaSigma t a ≠ 0 := mt (thetaSigma_zero_iff_lattice_of_pos ht ht a).mp haL
  have hconst : 2 * C ^ 2 = (c : ℂ) * (thetaSigma t a)⁻¹ ^ 2 := by
    rw [hC]
    field_simp [hσ]
  have square (z : ℂ) (hz : z ∉ L.lattice) :
      G z = (c : ℂ) * (thetaSigma t a)⁻¹ ^ 2 * thetaSpinor t a m z ^ 2 := by
    change -(puncturedImmersionCoefficient L Xg z 0 +
      I * puncturedImmersionCoefficient L Xg z 1) = _
    rw [he z hz]
    calc
      _ = 2 * (weierstrassSpinorOne t a m C z) ^ 2 := by
        change -((weierstrassSpinorTwo t a m C z ^ 2 - weierstrassSpinorOne t a m C z ^ 2) +
          I * (I * (weierstrassSpinorTwo t a m C z ^ 2 + weierstrassSpinorOne t a m C z ^ 2))) = _
        rw [← mul_assoc I I, I_mul_I]
        ring
      _ = _ := by rw [weierstrassSpinorOne, mul_pow, ← mul_assoc, hconst]
  constructor
  · intro z hz
    constructor
    · exact ((puncturedImmersionCoefficient_analyticAt imm hz 0).add
        (analyticAt_const.mul (puncturedImmersionCoefficient_analyticAt imm hz 1))).neg
    · intro v
      change G z * v = _ ∧ G z * v = _
      rw [square z hz, thetaSpinorSectionMap_square ht a m z v]
      exact ⟨rfl, by ring⟩
  · intro z hz v
    have hregular := (paper_defprop_8_5_part_2 ht ha m Xg height root gauss hz v).1
    exact (congrArg (fun x : ℂ => x * v)
      (square z ((not_mem_gaussLogPoleSet L a z).mp hz).1)).trans hregular.symm

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_defprop_8_5_part_2
#print axioms TwoAxisHelicoid.Paper.paper_defprop_8_5_part_3_induced_iso
#print axioms TwoAxisHelicoid.Paper.paper_defprop_8_5_part_2_global
