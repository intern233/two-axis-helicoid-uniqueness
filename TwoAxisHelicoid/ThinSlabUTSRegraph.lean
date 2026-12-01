import TwoAxisHelicoid.ThinSlabUTSBasics
import TwoAxisHelicoid.QuantitativeProjectedImmersionGraph
import TwoAxisHelicoid.HorizontalPlaneComplexGraph
import TwoAxisHelicoid.LogarithmicGraphRegularity

/-!
# Thin-slab UTS re-graphing (local horizontal sheet for Lemma 4.3 / Node B4)

Re-graphs a single sheet of a slightly tilted `AlmostFlatMultigraph` (`sin φ + ε ≤ 1 / 2`)
over a horizontal disk of radius `ρ₀ / 10` as a classical minimal graph `v`, and combines it
with `thin_slab_outer_slope` to obtain the outer normal tilt bound `1860 * √(h / ρ₀)`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Metric Matrix Topology Filter
open scoped Matrix RealInnerProductSpace ContDiff

/-- Helper: Cartesian branch immersion bounds (`‖d‖ ≤ ‖DZ_euc d‖` and vertical projection
`|⟪DZ_euc d, e₃⟫| ≤ (sin φ + ε) ‖DZ_euc d‖`) on `ball 0 (ρ₀ / 2)`. -/
private theorem thin_slab_sheet_immersion_bounds {P : Type*} [TopologicalSpace P]
    {X : P → Fin 3 → ℝ} {κ : P → ℝ} {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)}
    {Ψ : ℂ → P} {u : ℂ → ℝ} {ρ₁ ρ₂ α : ℝ} {N : ℕ} {ε : ℝ}
    (mg : AlmostFlatMultigraph X κ T Ψ u ρ₁ ρ₂ α N ε)
    (hε : 0 ≤ ε) {w₀ : ℂ} (hball : ball w₀ 1 ⊆ almostFlatLogRegion ρ₁ ρ₂ α N) :
    let ρ₀ : ℝ := Real.exp w₀.re
    let ũ : ℂ → ℝ := u ∘ logarithmicGraphBranch w₀
    let c₀ : Fin 3 → ℝ := ![(exp w₀).re, (exp w₀).im, 0]
    let Z : ℂ → Fin 3 → ℝ := fun z => T.symm (c₀ + euclideanGraph ũ z)
    let Z_euc : ℂ → SurfaceEuclideanSpace := coordinateToEuclidean ∘ Z
    let lam : ℝ := Real.sqrt ((T ![0, 0, 1] 0) ^ 2 + (T ![0, 0, 1] 1) ^ 2) + ε
    (∀ z ∈ ball (0 : ℂ) (ρ₀ / 2),
      ContDiffAt ℝ ∞ ũ z ∧ MinimalGraphEquation ũ z ∧
      X (Ψ (logarithmicGraphBranch w₀ z)) = Z z ∧
      (∀ d : ℂ, fderiv ℝ Z z d = T.symm ![d.re, d.im, fderiv ℝ ũ z d]) ∧
      (∀ d : ℂ, ‖d‖ ≤ 1 * ‖fderiv ℝ Z_euc z d‖) ∧
      (∀ d : ℂ, |⟪fderiv ℝ Z_euc z d, coordinateToEuclidean (![0, 0, 1] : Fin 3 → ℝ)⟫| ≤
        lam * ‖fderiv ℝ Z_euc z d‖)) ∧
    ContDiffOn ℝ ∞ Z_euc (ball (0 : ℂ) (ρ₀ / 2)) := by
  intro ρ₀ ũ c₀ Z Z_euc lam
  have hnorm_exp : ‖exp w₀‖ = ρ₀ := Complex.norm_exp w₀
  have hsin_nn : 0 ≤ Real.sqrt ((T ![0, 0, 1] 0) ^ 2 + (T ![0, 0, 1] 1) ^ 2) := Real.sqrt_nonneg _
  have hlam_nn : 0 ≤ lam := add_nonneg hsin_nn hε
  have hbranch := logarithmic_minimal_graph_cartesian_branch
    (fun z hz => mg.smooth z (hball hz)) (fun z hz => mg.minimal z (hball hz))
  have hũ_data (z : ℂ) (hz : z ∈ ball (0 : ℂ) (ρ₀ / 2)) :
      ContDiffAt ℝ ∞ ũ z ∧ MinimalGraphEquation ũ z ∧
        logarithmicGraph u (logarithmicGraphBranch w₀ z) = c₀ + euclideanGraph ũ z := by
    rw [← hnorm_exp] at hz; exact hbranch z hz
  have hZ_fderiv (z : ℂ) (hz : z ∈ ball (0 : ℂ) (ρ₀ / 2)) (d : ℂ) :
      fderiv ℝ Z z d = T.symm ![d.re, d.im, fderiv ℝ ũ z d] := by
    have hdiff : DifferentiableAt ℝ ũ z := (hũ_data z hz).1.differentiableAt (by simp)
    have h1 : HasFDerivAt (fun w => c₀ + euclideanGraph ũ w) (fderiv ℝ (euclideanGraph ũ) z) z :=
      (euclideanGraph_contDiffAt (hũ_data z hz).1 |>.differentiableAt (by simp)).hasFDerivAt.const_add c₀
    have h2 : HasFDerivAt Z (T.symm.toContinuousLinearMap.comp (fderiv ℝ (euclideanGraph ũ) z)) z :=
      T.symm.hasFDerivAt.comp z h1
    rw [h2.fderiv, ContinuousLinearMap.comp_apply, euclideanGraph_fderiv hdiff]; rfl
  have hZeuc_fderiv (z : ℂ) (hz : z ∈ ball (0 : ℂ) (ρ₀ / 2)) (d : ℂ) :
      fderiv ℝ Z_euc z d = coordinateToEuclidean (fderiv ℝ Z z d) := by
    have hdiff : DifferentiableAt ℝ Z z :=
      (T.symm.contDiff.contDiffAt.comp z
        (contDiffAt_const.add (euclideanGraph_contDiffAt (hũ_data z hz).1))).differentiableAt (by simp)
    rw [(coordinateToEuclidean.hasFDerivAt.comp z hdiff.hasFDerivAt).fderiv]; rfl
  have hunit_e : (T ![0, 0, 1] 0) ^ 2 + (T ![0, 0, 1] 1) ^ 2 + (T ![0, 0, 1] 2) ^ 2 = 1 := by
    have h := mg.orthogonal ![0, 0, 1] ![0, 0, 1]
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h
    nlinarith only [h]
  have he2_le : |T ![0, 0, 1] 2| ≤ 1 := by
    apply abs_le_of_sq_le_sq _ zero_le_one
    nlinarith only [hunit_e, sq_nonneg (T ![0, 0, 1] 0), sq_nonneg (T ![0, 0, 1] 1)]
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · have hbz : z ∈ ball (0 : ℂ) (‖exp w₀‖ / 2) := by rwa [hnorm_exp]
    have hmem : logarithmicGraphBranch w₀ z ∈ ball w₀ 1 := (logarithmicGraphBranch_control hbz).1
    have hZ_eq : X (Ψ (logarithmicGraphBranch w₀ z)) = Z z := by
      have hsym := congrArg T.symm (mg.graph _ (hball hmem))
      simp only [ContinuousLinearEquiv.symm_apply_apply] at hsym
      rw [hsym, (hũ_data z hz).2.2]
    have hũ_grad_le (d : ℂ) : |fderiv ℝ ũ z d| ≤ ε * ‖d‖ := by
      have hdu : DifferentiableAt ℝ u (logarithmicGraphBranch w₀ z) :=
        (mg.smooth _ (hball hmem)).differentiableAt (by simp)
      have hgn : ‖utsMgGrad ũ z‖ ≤ ε := by
        change ‖utsMgGrad (u ∘ logarithmicGraphBranch w₀) z‖ ≤ ε
        rw [uts_mg_branch_slope hbz hdu]
        exact almostFlatMultigraph_utsMgSlope_le mg hε (hball hmem)
      have hexp : fderiv ℝ ũ z d = d.re * fderiv ℝ ũ z 1 + d.im * fderiv ℝ ũ z I := by
        simpa only [smul_eq_mul] using real_linear_complex_expansion (fderiv ℝ ũ z) d
      rw [hexp]
      have hdsq : d.re ^ 2 + d.im ^ 2 = ‖d‖ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
      have hgsq : fderiv ℝ ũ z 1 ^ 2 + fderiv ℝ ũ z I ^ 2 = ‖utsMgGrad ũ z‖ ^ 2 :=
        (uts_mg_grad_norm_sq ũ z).symm
      apply abs_le_of_sq_le_sq _ (mul_nonneg hε (norm_nonneg d))
      have hcs : (d.re * fderiv ℝ ũ z 1 + d.im * fderiv ℝ ũ z I) ^ 2 ≤ ‖d‖ ^ 2 * ‖utsMgGrad ũ z‖ ^ 2 := by
        rw [← hdsq, ← hgsq]
        nlinarith only [sq_nonneg (d.re * fderiv ℝ ũ z I - d.im * fderiv ℝ ũ z 1)]
      have hgsq_le : ‖utsMgGrad ũ z‖ ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hgn 2
      nlinarith only [hcs, hgsq_le, sq_nonneg ‖d‖]
    have hlower (d : ℂ) : ‖d‖ ≤ 1 * ‖fderiv ℝ Z_euc z d‖ := by
      rw [one_mul, hZeuc_fderiv z hz d, hZ_fderiv z hz d,
        orthogonal_coord_norm_eq (orthogonal_symm mg.orthogonal)]
      apply le_of_sq_le_sq _ (norm_nonneg _)
      have hrhs : ‖coordinateToEuclidean ![d.re, d.im, fderiv ℝ ũ z d]‖ ^ 2 =
          d.re ^ 2 + d.im ^ 2 + fderiv ℝ ũ z d ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, coordinateToEuclidean_apply,
          EuclideanSpace.inner_toLp_toLp, star_trivial]
        simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring
      have hdsq : d.re ^ 2 + d.im ^ 2 = ‖d‖ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
      rw [hrhs]; nlinarith only [sq_nonneg (fderiv ℝ ũ z d), hdsq]
    have hheight (d : ℂ) :
        |⟪fderiv ℝ Z_euc z d, coordinateToEuclidean (![0, 0, 1] : Fin 3 → ℝ)⟫| ≤
          lam * ‖fderiv ℝ Z_euc z d‖ := by
      rw [hZeuc_fderiv z hz d, cartesian_vertical_physical_inner, hZ_fderiv z hz d]
      have hdot : (T.symm ![d.re, d.im, fderiv ℝ ũ z d]) 2 = ![d.re, d.im, fderiv ℝ ũ z d] ⬝ᵥ T ![0, 0, 1] := by
        have h1 : (T.symm ![d.re, d.im, fderiv ℝ ũ z d]) 2 =
            T.symm ![d.re, d.im, fderiv ℝ ũ z d] ⬝ᵥ ![0, 0, 1] := by simp [dotProduct, Fin.sum_univ_three]
        rw [h1, orthogonal_symm_dot_right mg.orthogonal]
      rw [hdot]
      simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      have hpart1 : |d.re * T ![0, 0, 1] 0 + d.im * T ![0, 0, 1] 1| ≤
          Real.sqrt ((T ![0, 0, 1] 0) ^ 2 + (T ![0, 0, 1] 1) ^ 2) * ‖d‖ := by
        apply abs_le_of_sq_le_sq _ (mul_nonneg hsin_nn (norm_nonneg d))
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        have hdsq : d.re ^ 2 + d.im ^ 2 = ‖d‖ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
        nlinarith only [sq_nonneg (d.re * T ![0, 0, 1] 1 - d.im * T ![0, 0, 1] 0), hdsq]
      have hpart2 : |fderiv ℝ ũ z d * T ![0, 0, 1] 2| ≤ ε * ‖d‖ := by
        rw [abs_mul]
        exact (mul_le_mul (hũ_grad_le d) he2_le (abs_nonneg _) (by positivity)).trans (by rw [mul_one])
      have hsum : |d.re * T ![0, 0, 1] 0 + d.im * T ![0, 0, 1] 1 + fderiv ℝ ũ z d * T ![0, 0, 1] 2| ≤
          lam * ‖d‖ := by
        calc _ ≤ |d.re * T ![0, 0, 1] 0 + d.im * T ![0, 0, 1] 1| + |fderiv ℝ ũ z d * T ![0, 0, 1] 2| :=
              abs_add_le _ _
          _ ≤ Real.sqrt ((T ![0, 0, 1] 0) ^ 2 + (T ![0, 0, 1] 1) ^ 2) * ‖d‖ + ε * ‖d‖ :=
              add_le_add hpart1 hpart2
          _ = lam * ‖d‖ := by ring
      have hlow := hlower d
      rw [one_mul, hZeuc_fderiv z hz d, hZ_fderiv z hz d] at hlow
      exact hsum.trans (mul_le_mul_of_nonneg_left hlow hlam_nn)
    exact ⟨(hũ_data z hz).1, (hũ_data z hz).2.1, hZ_eq, hZ_fderiv z hz, hlower, hheight⟩
  · have h1 : ContDiffAt ℝ ∞ (euclideanGraph ũ) z := euclideanGraph_contDiffAt (hũ_data z hz).1
    have h2 : ContDiffAt ℝ ∞ Z z := T.symm.contDiff.contDiffAt.comp z (contDiffAt_const.add h1)
    exact (coordinateToEuclidean.contDiff.contDiffAt.comp z h2).contDiffWithinAt

/-- **Local horizontal re-graphing of a slightly tilted multivalued sheet.** -/
theorem thin_slab_sheet_regraph_horizontal {P : Type*} [TopologicalSpace P]
    {X : P → Fin 3 → ℝ} {κ : P → ℝ} {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)}
    {Ψ : ℂ → P} {u : ℂ → ℝ} {ρ₁ ρ₂ α : ℝ} {N : ℕ} {ε : ℝ}
    (mg : AlmostFlatMultigraph X κ T Ψ u ρ₁ ρ₂ α N ε)
    (hε : 0 ≤ ε) {w₀ : ℂ} (hball : ball w₀ 1 ⊆ almostFlatLogRegion ρ₁ ρ₂ α N)
    (hlam : Real.sqrt ((T ![0, 0, 1] 0) ^ 2 + (T ![0, 0, 1] 1) ^ 2) + ε ≤ 1 / 2) :
    let ρ₀ : ℝ := Real.exp w₀.re
    let x' : ℂ := spatialGraphProjection 0 1 (X (Ψ w₀))
    let sinφ : ℝ := Real.sqrt ((T ![0, 0, 1] 0) ^ 2 + (T ![0, 0, 1] 1) ^ 2)
    let σ : ℝ := if 0 ≤ (T ![0, 0, 1]) 2 then 1 else -1
    ∃ (g : ℂ → ℂ) (v : ℂ → ℝ),
      g x' = 0 ∧
      (∀ y ∈ ball x' (ρ₀ / 10),
        g y ∈ ball (0 : ℂ) (ρ₀ / 4) ∧
        X (Ψ (logarithmicGraphBranch w₀ (g y))) = euclideanGraph v y ∧
        ContDiffAt ℝ ∞ v y ∧
        MinimalGraphEquation v y ∧
        fderiv ℝ v y 1 ^ 2 + fderiv ℝ v y I ^ 2 ≤ (sinφ + ε) ^ 2 / (1 - (sinφ + ε) ^ 2)) ∧
      ‖coordinateToEuclidean (T.symm (utsSlopeUnitNormal (utsMgSlope u w₀))) -
        σ • coordinateToEuclidean (![0, 0, 1] : Fin 3 → ℝ)‖ ≤
          Real.sqrt (fderiv ℝ v x' 1 ^ 2 + fderiv ℝ v x' I ^ 2) := by
  intro ρ₀ x' sinφ σ
  have hρ₀ : 0 < ρ₀ := Real.exp_pos w₀.re
  have hR_pos : 0 < ρ₀ / 2 := by positivity
  have hr_pos : 0 < ρ₀ / 10 := by positivity
  have hsin_nn : 0 ≤ sinφ := Real.sqrt_nonneg _
  set lam : ℝ := sinφ + ε with hlam_def
  have hlam_nn : 0 ≤ lam := add_nonneg hsin_nn hε
  set ũ : ℂ → ℝ := u ∘ logarithmicGraphBranch w₀
  set c₀ : Fin 3 → ℝ := ![(exp w₀).re, (exp w₀).im, 0]
  set Z : ℂ → Fin 3 → ℝ := fun z => T.symm (c₀ + euclideanGraph ũ z)
  set Z_euc : ℂ → SurfaceEuclideanSpace := coordinateToEuclidean ∘ Z
  obtain ⟨hZdata, hZ_smooth⟩ := thin_slab_sheet_immersion_bounds mg hε hball
  obtain ⟨s, hs0, hsec⟩ := quantitative_projected_immersion_graph
    cartesian_vertical_physical_unit hR_pos zero_le_one hr_pos (by linarith)
    hZ_smooth (fun z hz => (hZdata z hz).2.2.2.2.1)
    (fun z hz d => ((hZdata z hz).2.2.2.2.2 d).trans (by
      calc lam * ‖fderiv ℝ Z_euc z d‖ ≤ (1 / 2) * ‖fderiv ℝ Z_euc z d‖ :=
            mul_le_mul_of_nonneg_right hlam (norm_nonneg _)
        _ = ‖fderiv ℝ Z_euc z d‖ / 2 := by ring))
  let g : ℂ → ℂ := fun y => s (horizontalComplexReference (y - x'))
  let v : ℂ → ℝ := fun y => Z (g y) 2
  have hZ0 : Z 0 = X (Ψ w₀) := by
    have h := (hZdata 0 (mem_ball_self hR_pos)).2.2.1.symm; rwa [logarithmicGraphBranch_center] at h
  have hg_x' : g x' = 0 := by
    change s (horizontalComplexReference (x' - x')) = 0
    rw [sub_self, map_zero, hs0]
  have hball_ref (y : ℂ) (hy : y ∈ ball x' (ρ₀ / 10)) :
      horizontalComplexReference (y - x') ∈
        ball (0 : normalReferencePlane (coordinateToEuclidean (![0, 0, 1] : Fin 3 → ℝ))) (ρ₀ / 10) := by
    rw [mem_ball, dist_zero_right, horizontalComplexReference.norm_map]
    simpa only [mem_ball, dist_eq_norm] using hy
  have hgraph_eq (y : ℂ) (hy : y ∈ ball x' (ρ₀ / 10)) : Z (g y) = euclideanGraph v y := by
    have hproj := (hsec _ (hball_ref y hy)).2.1
    have hsub : Z_euc (g y) - Z_euc 0 = coordinateToEuclidean (Z (g y) - Z 0) := by simp [Z_euc, map_sub]
    rw [hsub, horizontal_reference_projection_eq] at hproj
    have hinj := horizontalComplexReference.injective hproj
    have hproj' : spatialGraphProjection 0 1 (Z (g y)) = y := by
      have hsub_sp : spatialGraphProjection 0 1 (Z (g y) - Z 0) =
          spatialGraphProjection 0 1 (Z (g y)) - spatialGraphProjection 0 1 (Z 0) := by
        apply Complex.ext <;> simp [spatialGraphProjection]
      rw [hsub_sp, hZ0] at hinj; linear_combination hinj
    ext j; fin_cases j
    · exact congrArg Complex.re hproj'
    · exact congrArg Complex.im hproj'
    · rfl
  have hZg_smooth (y : ℂ) (hy : y ∈ ball x' (ρ₀ / 10)) : ContDiffAt ℝ ∞ (Z ∘ g) y := by
    have hcomp : ContDiffAt ℝ ∞ ((Z_euc ∘ s) ∘ fun w => horizontalComplexReference (w - x')) y :=
      (hsec _ (hball_ref y hy)).2.2.1.comp y
        (horizontalComplexReference.toContinuousLinearMap.contDiff.contDiffAt.comp y
          (contDiffAt_id.sub contDiffAt_const))
    have h := surfaceCartesianEquiv.contDiff.contDiffAt.comp y hcomp
    simpa only [Function.comp_def, g, Z_euc, surfaceCartesian_toEuclidean] using h
  have hv_smooth (y : ℂ) (hy : y ∈ ball x' (ρ₀ / 10)) : ContDiffAt ℝ ∞ v y :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).contDiff.contDiffAt.comp y
      (hZg_smooth y hy)
  have hg_smooth (y : ℂ) (hy : y ∈ ball x' (ρ₀ / 10)) : ContDiffAt ℝ ∞ g y := by
    have hg_in2 : g y ∈ ball (0 : ℂ) (ρ₀ / 2) := ball_subset_ball (by linarith) (hsec _ (hball_ref y hy)).1
    have hZ_at : ContDiffAt ℝ ∞ Z (g y) :=
      T.symm.contDiff.contDiffAt.comp (g y) (contDiffAt_const.add (euclideanGraph_contDiffAt (hZdata _ hg_in2).1))
    have hZ_inj : Function.Injective (fderiv ℝ Z (g y)) := by
      intro d₁ d₂ hEq
      rw [(hZdata (g y) hg_in2).2.2.2.1 d₁, (hZdata (g y) hg_in2).2.2.2.1 d₂] at hEq
      have hinj := T.symm.injective hEq
      exact Complex.ext (congrFun hinj 0) (congrFun hinj 1)
    let projT : (Fin 3 → ℝ) →L[ℝ] ℂ :=
      (Complex.ofRealCLM.comp (ContinuousLinearMap.proj 0) +
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).smulRight I).comp
        T.toContinuousLinearMap
    have hleft (z : ℂ) : projT (Z z - T.symm c₀) = z := by
      have hTZ : T (Z z - T.symm c₀) = euclideanGraph ũ z := by
        simp only [Z, map_sub, ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel_left]
      apply Complex.ext <;> simp [projT, hTZ, euclideanGraph]
    have hcont_g : ContinuousAt g y := by
      have hgerm : g =ᶠ[𝓝 y] fun w => projT (Z (g w) - T.symm c₀) := by
        filter_upwards [isOpen_ball.mem_nhds hy] with w _; exact (hleft (g w)).symm
      exact (projT.continuous.continuousAt.comp ((hZg_smooth y hy).continuousAt.sub continuousAt_const)).congr
        hgerm.symm
    exact contDiffAt_of_comp_immersion hZ_at hZ_inj hcont_g (hZg_smooth y hy)
  have hv_min (y : ℂ) (hy : y ∈ ball x' (ρ₀ / 10)) : MinimalGraphEquation v y := by
    have hg_in2 : g y ∈ ball (0 : ℂ) (ρ₀ / 2) := ball_subset_ball (by linarith) (hsec _ (hball_ref y hy)).1
    have hmin_eucl : coordinateMeanCurvature (euclideanGraph ũ) (g y) = 0 :=
      (euclideanGraph_zero_mean_curvature_iff ((hZdata _ hg_in2).1.of_le (by norm_num))).mpr
        (hZdata _ hg_in2).2.1
    have hmin_Z : coordinateMeanCurvature Z (g y) = 0 := by
      have h1 := coordinate_minimal_orthogonal_affine T.symm (orthogonal_symm mg.orthogonal) (T.symm c₀) hmin_eucl
      have heq : (fun z => T.symm c₀ + T.symm (euclideanGraph ũ z)) = Z := by funext z; simp [Z, map_add]
      rwa [heq] at h1
    have hZ_at : ContDiffAt ℝ 2 Z (g y) :=
      (T.symm.contDiff.contDiffAt.comp (g y)
        (contDiffAt_const.add (euclideanGraph_contDiffAt (hZdata _ hg_in2).1))).of_le (by norm_num)
    have hmin_comp := minimal_surface_reparametrization hZ_at ((hg_smooth y hy).of_le (by norm_num)) hmin_Z
    have hgerm : euclideanGraph v =ᶠ[𝓝 y] Z ∘ g := by
      filter_upwards [isOpen_ball.mem_nhds hy] with w hw; exact (hgraph_eq w hw).symm
    rw [← coordinateMeanCurvature_congr hgerm] at hmin_comp
    exact (euclideanGraph_zero_mean_curvature_iff ((hv_smooth y hy).of_le (by norm_num))).mp hmin_comp
  have hv_grad (y : ℂ) (hy : y ∈ ball x' (ρ₀ / 10)) :
      fderiv ℝ v y 1 ^ 2 + fderiv ℝ v y I ^ 2 ≤ lam ^ 2 / (1 - lam ^ 2) := by
    have hg_in2 : g y ∈ ball (0 : ℂ) (ρ₀ / 2) := ball_subset_ball (by linarith) (hsec _ (hball_ref y hy)).1
    have hdiff_v : DifferentiableAt ℝ v y := (hv_smooth y hy).differentiableAt (by simp)
    have hdiff_g : DifferentiableAt ℝ g y := (hg_smooth y hy).differentiableAt (by simp)
    have hdiff_Zeuc : DifferentiableAt ℝ Z_euc (g y) :=
      ((hZ_smooth _ hg_in2).contDiffAt (isOpen_ball.mem_nhds hg_in2)).differentiableAt (by simp)
    have hgerm_euc : coordinateToEuclidean ∘ euclideanGraph v =ᶠ[𝓝 y] Z_euc ∘ g := by
      filter_upwards [isOpen_ball.mem_nhds hy] with w hw
      simp only [Function.comp_apply, Z_euc, hgraph_eq w hw]
    let d₀ : ℂ := ⟨fderiv ℝ v y 1, fderiv ℝ v y I⟩
    have hdir : fderiv ℝ v y d₀ = fderiv ℝ v y 1 ^ 2 + fderiv ℝ v y I ^ 2 := by
      simpa only [d₀, smul_eq_mul, sq] using real_linear_complex_expansion (fderiv ℝ v y) d₀
    have hfderiv_d₀ : coordinateToEuclidean ![d₀.re, d₀.im, fderiv ℝ v y d₀] =
        fderiv ℝ Z_euc (g y) (fderiv ℝ g y d₀) := by
      have hd := (euclideanGraph_contDiffAt (hv_smooth y hy)).differentiableAt (by simp)
      have h1 : fderiv ℝ (coordinateToEuclidean ∘ euclideanGraph v) y d₀ =
          coordinateToEuclidean ![d₀.re, d₀.im, fderiv ℝ v y d₀] := by
        rw [(coordinateToEuclidean.hasFDerivAt.comp y hd.hasFDerivAt).fderiv,
          ContinuousLinearMap.comp_apply, euclideanGraph_fderiv hdiff_v]
      have h2 : fderiv ℝ (Z_euc ∘ g) y d₀ = fderiv ℝ Z_euc (g y) (fderiv ℝ g y d₀) := by
        rw [(hdiff_Zeuc.hasFDerivAt.comp y hdiff_g.hasFDerivAt).fderiv]; rfl
      rw [← h1, hgerm_euc.fderiv_eq, h2]
    have hstep := (hZdata (g y) hg_in2).2.2.2.2.2 (fderiv ℝ g y d₀)
    rw [← hfderiv_d₀, cartesian_vertical_physical_inner] at hstep
    have hnorm_rhs : ‖coordinateToEuclidean ![d₀.re, d₀.im, fderiv ℝ v y d₀]‖ ^ 2 =
        (fderiv ℝ v y 1 ^ 2 + fderiv ℝ v y I ^ 2) + (fderiv ℝ v y 1 ^ 2 + fderiv ℝ v y I ^ 2) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, coordinateToEuclidean_apply,
        EuclideanSpace.inner_toLp_toLp, star_trivial]
      simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, d₀, hdir]; ring
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hstep 2
    rw [sq_abs, mul_pow, hnorm_rhs, hdir] at hsq
    set S : ℝ := fderiv ℝ v y 1 ^ 2 + fderiv ℝ v y I ^ 2
    simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hsq
    have hden : 0 < 1 - lam ^ 2 := by nlinarith only [hlam, hlam_nn]
    rw [le_div_iff₀ hden]
    by_cases hS0 : S = 0
    · rw [hS0, zero_mul]; positivity
    · have hS_pos : 0 < S := lt_of_le_of_ne (by positivity) (Ne.symm hS0)
      nlinarith only [hsq, hS_pos]
  have hnormal_at_x' :
      ‖coordinateToEuclidean (T.symm (utsSlopeUnitNormal (utsMgSlope u w₀))) -
        σ • coordinateToEuclidean (![0, 0, 1] : Fin 3 → ℝ)‖ ≤
          Real.sqrt (fderiv ℝ v x' 1 ^ 2 + fderiv ℝ v x' I ^ 2) := by
    set n_loc := utsSlopeUnitNormal (utsMgSlope u w₀)
    set n_surf := T.symm n_loc
    have hn_unit : n_surf ⬝ᵥ n_surf = 1 := by
      rw [orthogonal_symm mg.orthogonal, utsSlopeUnitNormal_dot_self]
    have hũ_slope0 : utsMgGrad ũ 0 = utsMgSlope u w₀ := by
      have h0 : (0 : ℂ) ∈ ball (0 : ℂ) (‖exp w₀‖ / 2) := mem_ball_self (by rw [Complex.norm_exp]; exact hR_pos)
      have hdu : DifferentiableAt ℝ u (logarithmicGraphBranch w₀ 0) := by
        rw [logarithmicGraphBranch_center]
        exact (mg.smooth w₀ (hball (mem_ball_self one_pos))).differentiableAt (by simp)
      simpa only [logarithmicGraphBranch_center] using uts_mg_branch_slope h0 hdu
    have horth_Z (d : ℂ) : n_surf ⬝ᵥ fderiv ℝ Z 0 d = 0 := by
      rw [(hZdata 0 (mem_ball_self hR_pos)).2.2.2.1 d, orthogonal_symm mg.orthogonal]
      have hd_exp : fderiv ℝ (u ∘ logarithmicGraphBranch w₀) 0 d =
          d.re * (utsMgSlope u w₀).re + d.im * (utsMgSlope u w₀).im := by
        have h1 := real_linear_complex_expansion (fderiv ℝ ũ 0) d
        simp only [smul_eq_mul] at h1
        have hre : fderiv ℝ ũ 0 1 = (utsMgSlope u w₀).re := by rw [← hũ_slope0]; rfl
        have him : fderiv ℝ ũ 0 I = (utsMgSlope u w₀).im := by rw [← hũ_slope0]; rfl
        rw [h1, hre, him]
      simp only [n_loc, utsSlopeUnitNormal, Pi.smul_apply, smul_eq_mul, dotProduct, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, hd_exp]; ring
    have htan_eq (d : ℂ) : ![d.re, d.im, fderiv ℝ v x' d] = fderiv ℝ Z 0 (fderiv ℝ g x' d) := by
      have hdiff_v := (hv_smooth x' (mem_ball_self hr_pos)).differentiableAt (by simp)
      have hdiff_g := (hg_smooth x' (mem_ball_self hr_pos)).differentiableAt (by simp)
      have hdz : DifferentiableAt ℝ Z (g x') := by
        rw [hg_x']
        exact (T.symm.contDiff.contDiffAt.comp 0
          (contDiffAt_const.add (euclideanGraph_contDiffAt (hZdata 0 (mem_ball_self hR_pos)).1))).differentiableAt (by simp)
      have hgerm : euclideanGraph v =ᶠ[𝓝 x'] Z ∘ g := by
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr_pos)] with w hw; exact (hgraph_eq w hw).symm
      rw [← euclideanGraph_fderiv hdiff_v d, hgerm.fderiv_eq,
        (hdz.hasFDerivAt.comp x' hdiff_g.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply, hg_x']
    have horth1 : n_surf 0 + fderiv ℝ v x' 1 * n_surf 2 = 0 := by
      have h := horth_Z (fderiv ℝ g x' 1); rw [← htan_eq 1] at h
      simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Complex.one_re, Complex.one_im] at h
      linarith only [h]
    have horthI : n_surf 1 + fderiv ℝ v x' I * n_surf 2 = 0 := by
      have h := horth_Z (fderiv ℝ g x' I); rw [← htan_eq I] at h
      simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Complex.I_re, Complex.I_im] at h
      linarith only [h]
    have hsign_pos : 0 ≤ σ * n_surf 2 := by
      have hunit_e : (T ![0, 0, 1] 0) ^ 2 + (T ![0, 0, 1] 1) ^ 2 + (T ![0, 0, 1] 2) ^ 2 = 1 := by
        have h := mg.orthogonal ![0, 0, 1] ![0, 0, 1]
        simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h; nlinarith only [h]
      have hn2 : n_surf 2 = n_loc ⬝ᵥ T ![0, 0, 1] := by
        have h1 : n_surf 2 = n_surf ⬝ᵥ ![0, 0, 1] := by simp [dotProduct, Fin.sum_univ_three]
        rw [h1, orthogonal_symm_dot_right mg.orthogonal]
      rw [hn2]
      set V0 := utsMgSlope u w₀
      have hV0_le : ‖V0‖ ≤ ε := almostFlatMultigraph_utsMgSlope_le mg hε (hball (mem_ball_self one_pos))
      have hW_pos : 0 < Real.sqrt (1 + ‖V0‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
      have hdot_exp : n_loc ⬝ᵥ T ![0, 0, 1] =
          (T ![0, 0, 1] 2 - (V0.re * T ![0, 0, 1] 0 + V0.im * T ![0, 0, 1] 1)) /
            Real.sqrt (1 + ‖V0‖ ^ 2) := by
        simp only [n_loc, utsSlopeUnitNormal, Pi.smul_apply, smul_eq_mul, dotProduct, Fin.sum_univ_three,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]; ring
      rw [hdot_exp, ← mul_div_assoc]
      apply div_nonneg _ hW_pos.le
      have hcs : |V0.re * T ![0, 0, 1] 0 + V0.im * T ![0, 0, 1] 1| ≤ sinφ * ‖V0‖ := by
        apply abs_le_of_sq_le_sq _ (mul_nonneg hsin_nn (norm_nonneg _))
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        have hVsq : V0.re ^ 2 + V0.im ^ 2 = ‖V0‖ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
        nlinarith only [sq_nonneg (V0.re * T ![0, 0, 1] 1 - V0.im * T ![0, 0, 1] 0), hVsq]
      have hsin_le : sinφ ≤ 1 / 2 := by linarith only [hlam, hε]
      have he2_ge : 1 / 2 ≤ |T ![0, 0, 1] 2| := by
        apply le_of_sq_le_sq _ (abs_nonneg _); rw [sq_abs]
        have hsq_sin := pow_le_pow_left₀ hsin_nn hsin_le 2
        rw [Real.sq_sqrt (by positivity)] at hsq_sin
        linarith only [hunit_e, hsq_sin]
      have hσ_abs : σ * T ![0, 0, 1] 2 = |T ![0, 0, 1] 2| := by
        dsimp only [σ]; split_ifs with h0
        · rw [one_mul, abs_of_nonneg h0]
        · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h0)]
      have hσ_1 : |σ| = 1 := by dsimp only [σ]; split_ifs <;> norm_num
      have h1 : |σ * (V0.re * T ![0, 0, 1] 0 + V0.im * T ![0, 0, 1] 1)| ≤ 1 / 4 := by
        rw [abs_mul, hσ_1, one_mul]
        exact hcs.trans (by nlinarith only [hsin_nn, hsin_le, hV0_le, hlam, hε])
      rw [mul_sub, hσ_abs]; linarith only [he2_ge, (abs_le.mp h1).2]
    exact thin_slab_horizontal_graph_normal_tilt_le hn_unit (by dsimp [σ]; split_ifs <;> simp) hsign_pos horth1 horthI
  refine ⟨g, v, hg_x', fun y hy => ?_, hnormal_at_x'⟩
  have hgy : g y ∈ ball (0 : ℂ) (ρ₀ / 4) := ball_subset_ball (by linarith) (hsec _ (hball_ref y hy)).1
  have hgy2 : g y ∈ ball (0 : ℂ) (ρ₀ / 2) := ball_subset_ball (by linarith) hgy
  exact ⟨hgy, (hZdata (g y) hgy2).2.2.1.trans (hgraph_eq y hy), hv_smooth y hy, hv_min y hy, hv_grad y hy⟩

/-- **Outer normal bound from thin slab (cm4 Lemma 4.3 applied via re-graphing).** -/
theorem thin_slab_sheet_outer_normal_bound {P : Type*} [TopologicalSpace P]
    {X : P → Fin 3 → ℝ} {κ : P → ℝ} {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)}
    {Ψ : ℂ → P} {u : ℂ → ℝ} {ρ₁ ρ₂ α : ℝ} {N : ℕ} {ε h c₃ : ℝ}
    (mg : AlmostFlatMultigraph X κ T Ψ u ρ₁ ρ₂ α N ε)
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 10) (hh : 0 < h)
    (htilt : Real.sqrt ((T ![0, 0, 1] 0) ^ 2 + (T ![0, 0, 1] 1) ^ 2) ≤ 21 / 100)
    {w₀ : ℂ} (hball : ball w₀ 1 ⊆ almostFlatLogRegion ρ₁ ρ₂ α N)
    (hρh : 5 * h ≤ Real.exp w₀.re)
    (slab : ∀ w ∈ ball w₀ 1, |X (Ψ w) 2 - c₃| ≤ h) :
    let σ : ℝ := if 0 ≤ (T ![0, 0, 1]) 2 then 1 else -1
    ‖coordinateToEuclidean (T.symm (utsSlopeUnitNormal (utsMgSlope u w₀))) -
      σ • coordinateToEuclidean (![0, 0, 1] : Fin 3 → ℝ)‖ ≤
        1860 * Real.sqrt (h / Real.exp w₀.re) := by
  intro σ
  set ρ₀ : ℝ := Real.exp w₀.re with hρ₀_def
  have hρ₀ : 0 < ρ₀ := Real.exp_pos w₀.re
  obtain ⟨g, v, -, hv_data, hnorm_le⟩ := thin_slab_sheet_regraph_horizontal mg hε0 hball (by linarith)
  set x' : ℂ := spatialGraphProjection 0 1 (X (Ψ w₀))
  set ρ_eff : ℝ := ρ₀ / 5 with hρ_eff_def
  have hρ_eff_pos : 0 < ρ_eff := by positivity
  have hhalf_eq : ρ_eff / 2 = ρ₀ / 10 := by rw [hρ_eff_def]; ring
  have hgrad_quarter : ∀ y ∈ ball x' (ρ_eff / 2), fderiv ℝ v y 1 ^ 2 + fderiv ℝ v y I ^ 2 ≤ 1 / 4 := by
    intro y hy
    rw [hhalf_eq] at hy
    set lam := Real.sqrt ((T ![0, 0, 1] 0) ^ 2 + (T ![0, 0, 1] 1) ^ 2) + ε
    have hlam31 : lam ≤ 31 / 100 := by dsimp [lam]; linarith
    have hlam0 : 0 ≤ lam := add_nonneg (Real.sqrt_nonneg _) hε0
    have hden : 0 < 1 - lam ^ 2 := by nlinarith only [hlam31, hlam0]
    exact (hv_data y hy).2.2.2.2.trans ((div_le_iff₀ hden).mpr (by nlinarith only [hlam31, hlam0]))
  have hslab_v : ∀ y ∈ ball x' (ρ_eff / 2), |v y - c₃| ≤ h := by
    intro y hy
    rw [hhalf_eq] at hy
    have hbr : logarithmicGraphBranch w₀ (g y) ∈ ball w₀ 1 :=
      (logarithmicGraphBranch_control (by rw [Complex.norm_exp]; exact ball_subset_ball (by linarith) (hv_data y hy).1)).1
    have hv_eq : v y = X (Ψ (logarithmicGraphBranch w₀ (g y))) 2 := by rw [(hv_data y hy).2.1]; rfl
    rw [hv_eq]; exact slab _ hbr
  set a : ℝ := fderiv ℝ v x' 1
  set b : ℝ := fderiv ℝ v x' I
  set r_grad : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
  have hgrad_bound : r_grad ≤ 830 * Real.sqrt (h / ρ_eff) := by
    by_cases hr0 : r_grad = 0
    · rw [hr0]; positivity
    · have hr_pos : 0 < r_grad := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr0)
      let d₀ : ℂ := ⟨a / r_grad, b / r_grad⟩
      have hsq : r_grad ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
      have hd₀_norm : ‖d₀‖ ≤ 1 := by
        apply le_of_sq_le_sq _ zero_le_one
        rw [Complex.sq_norm, Complex.normSq_apply]; dsimp [d₀]
        field_simp [hr_pos.ne']; nlinarith only [hsq]
      have hdir : fderiv ℝ v x' d₀ = r_grad := by
        have hexp := real_linear_complex_expansion (fderiv ℝ v x') d₀
        simp only [d₀, smul_eq_mul] at hexp; rw [hexp]; field_simp [hr_pos.ne']; nlinarith only [hsq]
      have hout := thin_slab_outer_slope hρ_eff_pos hh (by rw [hρ_eff_def]; linarith)
        (fun y hy => (hv_data y (by rwa [← hhalf_eq])).2.2.1)
        (fun y hy => (hv_data y (by rwa [← hhalf_eq])).2.2.2.1)
        hgrad_quarter hslab_v hd₀_norm
      rwa [hdir, abs_of_pos hr_pos] at hout
  have hconst : 830 * Real.sqrt (h / ρ_eff) ≤ 1860 * Real.sqrt (h / ρ₀) := by
    have heq : h / ρ_eff = 5 * (h / ρ₀) := by rw [hρ_eff_def]; field_simp [hρ₀.ne']
    rw [heq, Real.sqrt_mul (by norm_num)]
    have hc : 830 * Real.sqrt 5 ≤ 1860 := by
      apply le_of_sq_le_sq _ (by norm_num); rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith only [hc, Real.sqrt_nonneg (h / ρ₀)]
  exact hnorm_le.trans (hgrad_bound.trans hconst)

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.thin_slab_sheet_regraph_horizontal
#print axioms TwoAxisHelicoid.thin_slab_sheet_outer_normal_bound
