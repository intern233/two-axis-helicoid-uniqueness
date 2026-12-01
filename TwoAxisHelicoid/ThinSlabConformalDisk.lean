import TwoAxisHelicoid.ThinSlabStartPair
import TwoAxisHelicoid.OtherHalfDiskData
import TwoAxisHelicoid.ProperImmersionCompleteness
import TwoAxisHelicoid.MinimalSurfaceCurvatureScale
import TwoAxisHelicoid.SmoothMarkedCircleClass
import TwoAxisHelicoid.IntrinsicSurfaceMetric
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Metric.Euclidean
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Metric.Pullback.Immersion
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Metric.ChartDistance.FirstExit
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Conformal disk structure and ℝ³ packing helpers on a `ThinSlabVerticalDisk`

Provides two foundational tools for CM IV Lemma II.2.1 (Node D7) and Theorem II.2.2 (Node D1):

1. `thin_slab_euclidean_packing_pigeonhole`: purely combinatorial `ℝ³` cube-grid pigeonhole
   packing — among `(⌈2 √3 R / ε⌉ + 1)^3 + 1` points in `ball c R ⊂ SurfaceEuclideanSpace`,
   two distinct points lie at distance `< ε`.
2. `thin_slab_conformal_disk_structure`: equips the open disk `V` of any
   `ThinSlabVerticalDisk M Y V r β₀` with:
   * a homeomorphism `T : V ≃ₜ ℂ`,
   * an induced oriented isothermal complex-analytic (`ω`) atlas `S` (via
     `otherHalf_open_disk_induced_holomorphic_atlas`),
   * a continuous unit normal `N : V → SurfaceEuclideanSpace` perpendicular to `T_q V`,
   * the induced pullback `SmoothRiemannianMetric 𝓘(ℝ,ℂ) V` isometric to `coordinateToEuclidean ∘ Y|_V`,
   * invariance of `surfaceCurvatureScale`, compactness of closed intrinsic balls, properness of
     ambient balls, and exact agreement of `riemannianEDistOf g` with the ambient immersion distance
     on balls staying inside `V`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Metric Matrix Topology Filter Function Bundle Manifold InnerProductSpace
  MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry
open scoped Matrix RealInnerProductSpace ContDiff Manifold ENNReal

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-! ## 1. Purely combinatorial ℝ³ pigeonhole packing (for CM IV Lemma II.2.1) -/

/-- Cube-grid side count `m = ⌈2 √3 R / ε⌉ + 1` for packing `ball c R ⊂ ℝ³` by cubes of diameter `< ε`. -/
def thinSlabPackingGridSize (R ε : ℝ) : ℕ :=
  Nat.ceil (2 * Real.sqrt 3 * R / ε) + 1

/-- Pigeonhole threshold `n = m^3 + 1` guaranteeing a pair at distance `< ε` inside `ball c R ⊂ ℝ³`. -/
def thinSlabPackingCard (R ε : ℝ) : ℕ :=
  thinSlabPackingGridSize R ε ^ 3 + 1

theorem thinSlabPackingGridSize_pos (R ε : ℝ) : 0 < thinSlabPackingGridSize R ε :=
  Nat.succ_pos _

/-- **Elementary `ℝ³` pigeonhole packing**: any `thinSlabPackingCard R ε` points in
`ball c R ⊂ SurfaceEuclideanSpace` contain two distinct points at distance `< ε`. -/
theorem thin_slab_euclidean_packing_pigeonhole {c : SurfaceEuclideanSpace} {R ε : ℝ}
    (hR : 0 < R) (hε : 0 < ε) (x : Fin (thinSlabPackingCard R ε) → SurfaceEuclideanSpace)
    (hx : ∀ i, x i ∈ ball c R) :
    ∃ i j : Fin (thinSlabPackingCard R ε), i ≠ j ∧ dist (x i) (x j) < ε := by
  classical
  set m : ℕ := thinSlabPackingGridSize R ε with hm_def
  have hm_pos : 0 < m := thinSlabPackingGridSize_pos R ε
  have hm_real : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hm_gt : 2 * Real.sqrt 3 * R / ε < (m : ℝ) := by
    have h1 : 2 * Real.sqrt 3 * R / ε ≤ Nat.ceil (2 * Real.sqrt 3 * R / ε) := Nat.le_ceil _
    rw [hm_def]; unfold thinSlabPackingGridSize; push_cast; linarith
  let s : ℝ := 2 * R / (m : ℝ)
  have hs_pos : 0 < s := by positivity
  have hs_diag : Real.sqrt 3 * s < ε := by
    have h1 : Real.sqrt 3 * s = (2 * Real.sqrt 3 * R) / (m : ℝ) := by
      dsimp [s]; ring
    rw [h1, div_lt_iff₀ hm_real]
    have h2 := (div_lt_iff₀ hε).mp hm_gt
    nlinarith only [h2]
  have hcoord : ∀ (i : Fin (thinSlabPackingCard R ε)) (k : Fin 3),
      0 ≤ (x i k - (c k - R)) / s ∧ (x i k - (c k - R)) / s < (m : ℝ) := by
    intro i k
    have hdist : ‖x i - c‖ < R := by simpa [dist_eq_norm] using mem_ball.mp (hx i)
    have hk : |x i k - c k| < R := by
      have h1 : ‖(x i - c) k‖ ≤ ‖x i - c‖ := PiLp.norm_apply_le (x i - c) k
      simpa [Real.norm_eq_abs] using h1.trans_lt hdist
    rw [abs_lt] at hk
    constructor
    · exact div_nonneg (by linarith only [hk.1]) hs_pos.le
    · rw [div_lt_iff₀ hs_pos]
      have hms : (m : ℝ) * s = 2 * R := by dsimp [s]; field_simp [hm_real.ne']
      linarith only [hk.2, hms]
  let cell : Fin (thinSlabPackingCard R ε) → (Fin 3 → Fin m) := fun i k =>
    ⟨Nat.floor ((x i k - (c k - R)) / s),
      (Nat.floor_lt (hcoord i k).1).mpr (hcoord i k).2⟩
  have hcard : Fintype.card (Fin 3 → Fin m) < Fintype.card (Fin (thinSlabPackingCard R ε)) := by
    simp only [Fintype.card_fun, Fintype.card_fin]
    rw [hm_def]
    unfold thinSlabPackingCard
    omega
  obtain ⟨i, j, hij, hcell⟩ := Fintype.exists_ne_map_eq_of_card_lt cell hcard
  refine ⟨i, j, hij, ?_⟩
  have hcoord_diff : ∀ k : Fin 3, |x i k - x j k| ≤ s := by
    intro k
    have hfk : Nat.floor ((x i k - (c k - R)) / s) = Nat.floor ((x j k - (c k - R)) / s) :=
      congrArg Fin.val (congrFun hcell k)
    have hi_lo : (Nat.floor ((x i k - (c k - R)) / s) : ℝ) ≤ (x i k - (c k - R)) / s :=
      Nat.floor_le (hcoord i k).1
    have hi_hi : (x i k - (c k - R)) / s < (Nat.floor ((x i k - (c k - R)) / s) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hj_lo : (Nat.floor ((x j k - (c k - R)) / s) : ℝ) ≤ (x j k - (c k - R)) / s :=
      Nat.floor_le (hcoord j k).1
    have hj_hi : (x j k - (c k - R)) / s < (Nat.floor ((x j k - (c k - R)) / s) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    rw [← hfk] at hj_lo hj_hi
    have hdiv : |(x i k - x j k) / s| ≤ 1 := by
      have hsub : (x i k - x j k) / s =
          (x i k - (c k - R)) / s - (x j k - (c k - R)) / s := by ring
      rw [hsub, abs_le]
      constructor <;> linarith only [hi_lo, hi_hi, hj_lo, hj_hi]
    rw [abs_div, abs_of_pos hs_pos, div_le_one hs_pos] at hdiv
    exact hdiv
  have hsq : dist (x i) (x j) ^ 2 ≤ 3 * s ^ 2 := by
    rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
    have hterm : ∀ k : Fin 3, ‖(x i - x j) k‖ ^ 2 ≤ s ^ 2 := fun k => by
      rw [PiLp.sub_apply, Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hcoord_diff k) 2
    have hsum : ∑ k : Fin 3, ‖(x i - x j) k‖ ^ 2 ≤ ∑ _k : Fin 3, s ^ 2 :=
      Finset.sum_le_sum fun k _ => hterm k
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using hsum
  have hnorm_le : dist (x i) (x j) ≤ Real.sqrt 3 * s := by
    have h1 : dist (x i) (x j) ^ 2 ≤ (Real.sqrt 3 * s) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      exact hsq
    exact (sq_le_sq₀ dist_nonneg (by positivity)).mp h1
  exact lt_of_le_of_lt hnorm_le hs_diag

/-! ## 2. Homeomorphism `V ≃ₜ ℂ` from `ThinSlabVerticalDisk` -/

/-- The open disk `V` of any `ThinSlabVerticalDisk` is homeomorphic to `ℂ`. -/
theorem thinSlabOpenHomeoPlane {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀) :
    Nonempty ((⟨V, d.openV⟩ : TopologicalSpace.Opens M) ≃ₜ ℂ) := by
  obtain ⟨H, hH⟩ := d.closedDisk
  let V₀ : TopologicalSpace.Opens M := ⟨V, d.openV⟩
  have hBallSub : ball (0 : ℂ) 1 ⊆ closedBall (0 : ℂ) 1 := ball_subset_closedBall
  have hVSub : V ⊆ closure V := subset_closure
  let toV : ball (0 : ℂ) 1 → V₀ := fun z =>
    ⟨(H ⟨z.1, hBallSub z.2⟩).1, (hH ⟨z.1, hBallSub z.2⟩).mp z.2⟩
  let ofV : V₀ → ball (0 : ℂ) 1 := fun v =>
    ⟨(H.symm ⟨v.1, hVSub v.2⟩).1, by
      have hv : (H (H.symm ⟨v.1, hVSub v.2⟩)).1 ∈ V := by
        rw [H.apply_symm_apply]; exact v.2
      exact (hH (H.symm ⟨v.1, hVSub v.2⟩)).mpr hv⟩
  have hBallV : ball (0 : ℂ) 1 ≃ₜ V₀ :=
    { toFun := toV
      invFun := ofV
      left_inv := fun z => Subtype.ext (by
        change (H.symm ⟨(H ⟨z.1, hBallSub z.2⟩).1, _⟩).1 = z.1
        exact congrArg Subtype.val (H.symm_apply_apply ⟨z.1, hBallSub z.2⟩))
      right_inv := fun v => Subtype.ext (by
        change (H ⟨(H.symm ⟨v.1, hVSub v.2⟩).1, _⟩).1 = v.1
        exact congrArg Subtype.val (H.apply_symm_apply ⟨v.1, hVSub v.2⟩))
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        exact continuous_subtype_val.comp
          (H.continuous.comp (Continuous.subtype_mk continuous_subtype_val _))
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        exact continuous_subtype_val.comp
          (H.symm.continuous.comp (Continuous.subtype_mk continuous_subtype_val _)) }
  let e := OpenPartialHomeomorph.univBall (E := ℂ) (0 : ℂ) (1 : ℝ)
  have hPlaneBall : ℂ ≃ₜ ball (0 : ℂ) 1 :=
    (Homeomorph.Set.univ ℂ).symm.trans
      ((Homeomorph.setCongr (OpenPartialHomeomorph.univBall_source (E := ℂ) (0 : ℂ) (1 : ℝ)).symm).trans
        (e.toHomeomorphSourceTarget.trans
          (Homeomorph.setCongr (OpenPartialHomeomorph.univBall_target (E := ℂ) (0 : ℂ) zero_lt_one))))
  exact ⟨hBallV.symm.trans hPlaneBall.symm⟩

/-! ## 3. Conformal atlas, unit normal, pullback metric, and intrinsic distance agreement -/

/-- Every `OrientedIsothermalChart` satisfies `ConformalCoordinateDerivatives` on its target. -/
theorem orientedIsothermalChart_conformal {M : Type*} [TopologicalSpace M]
    {F N : M → Fin 3 → ℝ} {e : OpenPartialHomeomorph M ℂ}
    (he : OrientedIsothermalChart F N e) {y : ℂ} (hy : y ∈ e.target) :
    ConformalCoordinateDerivatives (F ∘ e.symm) y := by
  have hdiff : DifferentiableAt ℝ (F ∘ e.symm) y := (he.1 y hy).1.differentiableAt (by simp)
  rw [conformalCoordinateDerivatives_iff_dot hdiff]
  obtain ⟨⟨a, _, hiso⟩, _⟩ := he.2 y hy
  set L := fderiv ℝ (F ∘ e.symm) y
  have h1 : L 1 ⬝ᵥ L 1 = a := by simpa [Complex.normSq_one] using hiso 1
  have hI : L Complex.I ⬝ᵥ L Complex.I = a := by simpa [Complex.normSq_I] using hiso Complex.I
  have h1I : L (1 + Complex.I) ⬝ᵥ L (1 + Complex.I) = 2 * a := by
    have hns : Complex.normSq (1 + Complex.I) = 2 := by
      simp [Complex.normSq_apply]
      norm_num
    simpa [hns, mul_comm] using hiso (1 + Complex.I)
  have hexp : L (1 + Complex.I) ⬝ᵥ L (1 + Complex.I) =
      L 1 ⬝ᵥ L 1 + 2 * (L 1 ⬝ᵥ L Complex.I) + L Complex.I ⬝ᵥ L Complex.I := by
    rw [map_add, add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm (L Complex.I) (L 1)]
    ring
  refine ⟨by linarith only [h1, hI], by linarith only [h1, hI, h1I, hexp]⟩

/-- Ambient L² distance in `SurfaceEuclideanSpace` is at most `√3` times the sup-norm distance
in `Fin 3 → ℝ`. -/
theorem thinSlab_euclidean_dist_le_sqrt3_fin3 (x y : Fin 3 → ℝ) :
    dist (coordinateToEuclidean x) (coordinateToEuclidean y) ≤ Real.sqrt 3 * dist x y := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  have hsq : ‖coordinateToEuclidean (x - y)‖ ^ 2 ≤ (Real.sqrt 3 * ‖x - y‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    have hterm : ∀ k : Fin 3, ‖coordinateToEuclidean (x - y) k‖ ^ 2 ≤ ‖x - y‖ ^ 2 := fun k => by
      have h1 : ‖(x - y) k‖ ≤ ‖x - y‖ := norm_le_pi_norm (x - y) k
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hsum : ∑ k : Fin 3, ‖coordinateToEuclidean (x - y) k‖ ^ 2 ≤ ∑ _k : Fin 3, ‖x - y‖ ^ 2 :=
      Finset.sum_le_sum fun k _ => hterm k
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using hsum
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Smoothness (`C^∞`) of `coordinateToEuclidean ∘ Y` on any `ThinSlabVerticalDisk`. -/
theorem thinSlabDiskEuclideanSmoothInf {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀) :
    ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) ∞ (coordinateToEuclidean ∘ Y) := by
  intro a
  rw [contMDiffAt_iff]
  refine ⟨(coordinateToEuclidean.continuous.comp d.closedEmbedding.continuous).continuousAt, ?_⟩
  have ha := (chartAt ℂ a).map_source (mem_chart_source ℂ a)
  exact (coordinateToEuclidean.contDiff.contDiffAt.comp _ (d.regular a _ ha).1).contDiffWithinAt

/-- Smoothness (`C¹`) of `coordinateToEuclidean ∘ Y` on any `ThinSlabVerticalDisk`. -/
theorem thinSlabDiskEuclideanSmooth {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀) :
    ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) 1 (coordinateToEuclidean ∘ Y) :=
  (thinSlabDiskEuclideanSmoothInf d).of_le (by simp)

/-- Injectivity of `mfderiv` for `coordinateToEuclidean ∘ F` from `RegularImmersionChart`. -/
theorem thinSlab_mfderiv_injective_of_regular {P : Type*} [TopologicalSpace P] [ChartedSpace ℂ P]
    [IsManifold 𝓘(ℝ,ℂ) ∞ P] {F : P → Fin 3 → ℝ}
    (hsm : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) 1 (coordinateToEuclidean ∘ F))
    (hreg : ∀ q : P, RegularImmersionChart F (chartAt ℂ q)) (q : P) :
    Function.Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ F) q) := by
  have hq := (chartAt ℂ q).map_source (mem_chart_source ℂ q)
  have hmd : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ F) q :=
    (hsm q).mdifferentiableAt one_ne_zero
  have hmf : mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ F) q =
      (tangentSpaceCastModel 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean (F q))).symm.toContinuousLinearMap.comp
        ((fderiv ℝ (coordinateToEuclidean ∘ F ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)).comp
          (tangentSpaceCastModel 𝓘(ℝ,ℂ) q).toContinuousLinearMap) := by
    rw [mfderiv]
    simp only [hmd, ↓reduceIte]
    ext v
    simp [writtenInExtChartAt, extChartAt, modelWithCornersSelf_coe, fderivWithin_univ,
      Function.comp_assoc, tangentSpaceCastModel]
  have hfd : fderiv ℝ (coordinateToEuclidean ∘ F ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) =
      coordinateToEuclidean.toContinuousLinearMap.comp
        (fderiv ℝ (F ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)) :=
    (coordinateToEuclidean.hasFDerivAt.comp _
      ((hreg q _ hq).1.differentiableAt (by simp)).hasFDerivAt).fderiv
  have hcoord_inj : Function.Injective coordinateToEuclidean :=
    surfaceCartesianEquiv.symm.injective
  rw [hmf, hfd]
  exact (tangentSpaceCastModel 𝓘(ℝ,SurfaceEuclideanSpace) _).symm.injective.comp
    ((hcoord_inj.comp (hreg q _ hq).2).comp (tangentSpaceCastModel 𝓘(ℝ,ℂ) q).injective)

/-- Injectivity of `mvfderiv` for `coordinateToEuclidean ∘ Y` on any `ThinSlabVerticalDisk`. -/
theorem thinSlabDiskEuclideanImmersion {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀) (a : M) :
    Function.Injective (mvfderiv 𝓘(ℝ,ℂ) (coordinateToEuclidean ∘ Y) a) :=
  (NormedSpace.fromTangentSpace (𝕜 := ℝ) (coordinateToEuclidean (Y a))).injective.comp
    (thinSlab_mfderiv_injective_of_regular (thinSlabDiskEuclideanSmooth d) d.regular a)

/-- The tangent bundle of any `T2Space` smooth complex-modeled manifold is `T2Space`. -/
private theorem tangentBundle_t2Space_of_t2 {P : Type*} [TopologicalSpace P] [T2Space P]
    [ChartedSpace ℂ P] [IsManifold 𝓘(ℝ,ℂ) ∞ P] :
    T2Space (TangentBundle 𝓘(ℝ,ℂ) P) := by
  refine ⟨fun x y hxy => ?_⟩
  by_cases hbase : x.1 = y.1
  · let e := trivializationAt ℂ (TangentSpace 𝓘(ℝ,ℂ)) x.1
    have hx : x ∈ e.source := by
      rw [e.mem_source]
      exact mem_baseSet_trivializationAt ℂ (TangentSpace 𝓘(ℝ,ℂ)) x.1
    have hy : y ∈ e.source := by
      have : y.1 ∈ e.baseSet := hbase ▸ mem_baseSet_trivializationAt ℂ (TangentSpace 𝓘(ℝ,ℂ)) x.1
      rwa [e.mem_source]
    have hne : e x ≠ e y := fun heq => hxy (by
      change e.toOpenPartialHomeomorph x = e.toOpenPartialHomeomorph y at heq
      have h1 := congrArg e.toOpenPartialHomeomorph.symm heq
      rwa [e.toOpenPartialHomeomorph.left_inv hx, e.toOpenPartialHomeomorph.left_inv hy] at h1)
    obtain ⟨U, W, hUo, hWo, hxU, hyW, hdisj⟩ := t2_separation hne
    refine ⟨e.source ∩ e ⁻¹' U, e.source ∩ e ⁻¹' W,
      e.continuousOn.isOpen_inter_preimage e.open_source hUo,
      e.continuousOn.isOpen_inter_preimage e.open_source hWo,
      ⟨hx, hxU⟩, ⟨hy, hyW⟩, ?_⟩
    exact hdisj.preimage e |>.mono inter_subset_right inter_subset_right
  · obtain ⟨U, W, hUo, hWo, hxU, hyW, hdisj⟩ := t2_separation hbase
    have hproj : Continuous (Bundle.TotalSpace.proj : TangentBundle 𝓘(ℝ,ℂ) P → P) :=
      FiberBundle.continuous_proj ℂ (TangentSpace 𝓘(ℝ,ℂ))
    exact ⟨Bundle.TotalSpace.proj ⁻¹' U, Bundle.TotalSpace.proj ⁻¹' W,
      hUo.preimage hproj, hWo.preimage hproj, hxU, hyW, hdisj.preimage _⟩

/-- Complete conformal minimal disk package on the open disk `V` of a `ThinSlabVerticalDisk`. -/
theorem thin_slab_conformal_disk_structure {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀) :
    let V₀ : TopologicalSpace.Opens M := ⟨V, d.openV⟩
    let YV : V₀ → Fin 3 → ℝ := fun v => Y v.1
    ∃ (_ : V₀ ≃ₜ ℂ) (S : ChartedSpace ℂ V₀) (N : V₀ → SurfaceEuclideanSpace),
      let _ : ChartedSpace ℂ V₀ := S
      ∃ (_ : IsManifold 𝓘(ℂ,ℂ) ω V₀) (_ : IsManifold 𝓘(ℝ,ℂ) ∞ V₀)
        (_ : SigmaCompactSpace V₀) (_ : PreconnectedSpace V₀)
        (_ : T2Space (TangentBundle 𝓘(ℝ,ℂ) V₀))
        (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) V₀),
        IsEmbedding YV ∧
        ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ YV ∧
        (∀ (q : V₀) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
          ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ YV) q v,
            mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ YV) q w⟫ =
            g.inner q v w) ∧
        (∀ q : V₀, RegularImmersionChart YV (chartAt ℂ q)) ∧
        (∀ q : V₀, coordinateMeanCurvature (YV ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0) ∧
        (∀ x : V₀, ∀ y ∈ (chartAt ℂ x).target,
          ConformalCoordinateDerivatives (YV ∘ (chartAt ℂ x).symm) y) ∧
        Continuous N ∧ (∀ q : V₀, ‖N q‖ = 1) ∧
        (∀ (q : V₀) (v : ℂ),
          ⟪coordinateToEuclidean (fderiv ℝ (YV ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0) ∧
        (∀ q : V₀, surfaceCurvatureScale YV q = surfaceCurvatureScale Y q.1) ∧
        (∀ (p : V₀) {ρ : ℝ}, 0 ≤ ρ →
          dist (coordinateToEuclidean (Y p.1)) 0 + 2 * ρ < 2 * r →
          IsClosed (range YV ∩ closedBall (YV p) ρ)) ∧
        (∀ (p : V₀) {ρ : ℝ}, 0 ≤ ρ →
          dist (coordinateToEuclidean (Y p.1)) 0 + ρ < 2 * r →
          IsCompact {q : V₀ | riemannianEDistOf g p q ≤ ENNReal.ofReal ρ}) ∧
        (∀ (p : V₀) {ρ : ℝ}, 0 < ρ →
          dist (coordinateToEuclidean (Y p.1)) 0 + ρ < 2 * r →
          ∀ q : V₀,
            riemannianEDistOf g p q < ENNReal.ofReal ρ ↔
              let _ : T3Space M := d.closedEmbedding.isEmbedding.t3Space
              @edist M (euclideanImmersionEMetricSpace (coordinateToEuclidean ∘ Y)
                (thinSlabDiskEuclideanSmooth d) (thinSlabDiskEuclideanImmersion d)).toEDist
                p.1 q.1 < ENNReal.ofReal ρ) := by
  classical
  intro V₀ YV
  obtain ⟨T⟩ := thinSlabOpenHomeoPlane d
  obtain ⟨Ntrans, _, S, hManC, hCharts⟩ :=
    otherHalf_open_disk_induced_holomorphic_atlas d.regular d.minimal T
  let _ : ChartedSpace ℂ V₀ := S
  have hManR : IsManifold 𝓘(ℝ,ℂ) ∞ V₀ := complex_curve_underlying_real_manifold V₀
  have hSigma : SigmaCompactSpace V₀ := by
    refine ⟨⟨fun n => T.symm '' closedBall (0 : ℂ) n,
      fun n => (isCompact_closedBall (0 : ℂ) n).image T.symm.continuous, ?_⟩⟩
    ext v; simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_ge ‖T v‖
    exact ⟨n, T v, mem_closedBall_zero_iff.mpr hn, T.symm_apply_apply v⟩
  have hPreconn : PreconnectedSpace V₀ :=
    ⟨by
      have : (univ : Set V₀) = T.symm '' univ := by simp
      rw [this]
      exact isPreconnected_univ.image T.symm T.symm.continuous.continuousOn⟩
  have hT2TB : T2Space (TangentBundle 𝓘(ℝ,ℂ) V₀) := tangentBundle_t2Space_of_t2
  have hRegV : ∀ q : V₀, RegularImmersionChart YV (chartAt ℂ q) :=
    fun q => (hCharts (chartAt ℂ q) (chart_mem_atlas ℂ q)).1
  have hConfV : ∀ x : V₀, ∀ y ∈ (chartAt ℂ x).target,
      ConformalCoordinateDerivatives (YV ∘ (chartAt ℂ x).symm) y :=
    fun x _ hy => orientedIsothermalChart_conformal (hCharts (chartAt ℂ x) (chart_mem_atlas ℂ x)) hy
  have hEmbYV : IsEmbedding YV := d.closedEmbedding.isEmbedding.comp IsEmbedding.subtypeVal
  have hSmoothYV : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ YV := by
    intro q
    rw [contMDiffAt_iff]
    refine ⟨hEmbYV.continuous.continuousAt, ?_⟩
    have hq : (chartAt ℂ q) q ∈ (chartAt ℂ q).target := (chartAt ℂ q).map_source (mem_chart_source ℂ q)
    simpa [writtenInExtChartAt, extChartAt, modelWithCornersSelf_coe, Function.comp_assoc] using
      (hRegV q _ hq).1.contDiffWithinAt
  have hMinV : ∀ q : V₀, coordinateMeanCurvature (YV ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0 := by
    intro q
    have hq : (chartAt ℂ q) q ∈ (chartAt ℂ q).target := (chartAt ℂ q).map_source (mem_chart_source ℂ q)
    have hlift : RegularImmersionChart Y (otherHalfLiftOpenChart V₀ (chartAt ℂ q)) :=
      fun y hy => hRegV q y hy
    exact minimal_surface_chart_meanCurvature_zero d.regular d.minimal hlift hq
  let XV : V₀ → SurfaceEuclideanSpace := coordinateToEuclidean ∘ YV
  have hSmoothXV : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) ∞ XV :=
    coordinateToEuclidean.contDiff.contMDiff.comp hSmoothYV
  have hImmXV : ∀ q : V₀, Function.Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) XV q) :=
    thinSlab_mfderiv_injective_of_regular (hSmoothXV.of_le (by simp)) hRegV
  let g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) V₀ :=
    (euclideanMetric (E := SurfaceEuclideanSpace)).pullback XV hSmoothXV hImmXV
  have hIso : ∀ (q : V₀) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) XV q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) XV q w⟫ = g.inner q v w :=
    fun _ _ _ => rfl
  let N : V₀ → SurfaceEuclideanSpace := fun q =>
    euclideanUnitChartNormal (YV ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)
  have hN_unit : ∀ q : V₀, ‖N q‖ = 1 := fun q =>
    euclideanUnitChartNormal_unit (hRegV q _ ((chartAt ℂ q).map_source (mem_chart_source ℂ q))).2
  have hN_perp : ∀ (q : V₀) (v : ℂ),
      ⟪coordinateToEuclidean (fderiv ℝ (YV ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0 := by
    intro q v
    have hq := (chartAt ℂ q).map_source (mem_chart_source ℂ q)
    exact (chartEuclideanTangent_iff_unitNormal (hRegV q _ hq).2 _).mp ⟨v, rfl⟩
  have hN_cont : Continuous N := by
    rw [continuous_iff_continuousAt]
    intro y
    let e := chartAt ℂ y
    have hy : y ∈ e.source := mem_chart_source ℂ y
    have hye : e y ∈ e.target := e.map_source hy
    have hloc : ContinuousAt (fun x : V₀ => euclideanUnitChartNormal (YV ∘ e.symm) (e x)) y :=
      (euclideanUnitChartNormal_contDiffAt ((hRegV y _ hye).1.of_le (by norm_num))
        (hRegV y _ hye).2).continuousAt.comp (e.continuousAt hy)
    refine hloc.congr_of_eventuallyEq ?_
    filter_upwards [e.open_source.mem_nhds hy] with x hx
    let ex := chartAt ℂ x
    have hxs : x ∈ ex.source := mem_chart_source ℂ x
    let f := ex.symm.trans e
    have hfs : ex x ∈ f.source := ⟨ex.map_source hxs, by
      change ex.symm (ex x) ∈ e.source; rwa [ex.left_inv hxs]⟩
    have hfx : f (ex x) = e x := congrArg e (ex.left_inv hxs)
    have hgerm : (YV ∘ ex.symm) =ᶠ[𝓝 (ex x)] ((YV ∘ e.symm) ∘ f) := by
      filter_upwards [f.open_source.mem_nhds hfs] with w hw
      exact congrArg YV (e.left_inv hw.2).symm
    have hYf : DifferentiableAt ℝ (YV ∘ e.symm) (f (ex x)) := by
      rw [hfx]; exact (hRegV y _ (e.map_source hx)).1.differentiableAt (by simp)
    have hhol : DifferentiableAt ℂ f (ex x) :=
      isothermalChart_holomorphic_transition
        (hCharts ex (chart_mem_atlas ℂ x)) (hCharts e (chart_mem_atlas ℂ y)) hfs
    have hfd : DifferentiableAt ℝ f (ex x) := hhol.restrictScalars ℝ
    have hcross := surfaceTangentCross_coordinate_change hgerm hYf hfd
    have hjac_pos : 0 < planeRealJacobian (fderiv ℝ f (ex x)) := by
      have hpos1 := ((hCharts ex (chart_mem_atlas ℂ x)).2 (ex x) (ex.map_source hxs)).2
      have hpos2 := ((hCharts e (chart_mem_atlas ℂ y)).2 (e x) (e.map_source hx)).2
      rw [ex.left_inv hxs] at hpos1
      rw [e.left_inv hx] at hpos2
      rw [hcross, hfx, smul_dotProduct, smul_eq_mul] at hpos1
      exact pos_of_mul_pos_left hpos1 hpos2.le
    dsimp only [N, euclideanUnitChartNormal]
    rw [hcross, hfx, map_smul, norm_smul, Real.norm_of_nonneg hjac_pos.le, smul_smul]
    congr 1
    field_simp [hjac_pos.ne']
  have hCurvEq : ∀ q : V₀, surfaceCurvatureScale YV q = surfaceCurvatureScale Y q.1 := by
    intro q
    have hlift : RegularImmersionChart Y (otherHalfLiftOpenChart V₀ (chartAt ℂ q)) :=
      fun y hy => hRegV q y hy
    have hmem : q.1 ∈ (otherHalfLiftOpenChart V₀ (chartAt ℂ q)).source :=
      ⟨q, mem_chart_source ℂ q, rfl⟩
    have hval : (otherHalfLiftOpenChart V₀ (chartAt ℂ q)) q.1 = (chartAt ℂ q) q := by
      change (if h : q.1 ∈ V₀ then (chartAt ℂ q) ⟨q.1, h⟩ else 0) = (chartAt ℂ q) q
      simp [q.2]
    have h1 := surfaceCurvatureScale_eq_in_chart d.regular d.minimal hlift hmem
    rw [otherHalfLiftOpenChart_comp_symm, hval] at h1
    exact h1.symm
  have hProper : ∀ (p : V₀) {ρ : ℝ}, 0 ≤ ρ →
      dist (coordinateToEuclidean (Y p.1)) 0 + 2 * ρ < 2 * r →
      IsClosed (range YV ∩ closedBall (YV p) ρ) := by
    intro p ρ hρ hinside
    have heq : range YV ∩ closedBall (YV p) ρ =
        (Y '' closure V) ∩ closedBall (Y p.1) ρ := by
      ext x; constructor
      · rintro ⟨⟨q, rfl⟩, hx⟩
        exact ⟨⟨q.1, subset_closure q.2, rfl⟩, hx⟩
      · rintro ⟨⟨q, hqcl, rfl⟩, hx⟩
        refine ⟨⟨⟨q, ?_⟩, rfl⟩, hx⟩
        by_contra hnotV
        have hfr : q ∈ frontier V := ⟨hqcl, by rw [d.openV.interior_eq]; exact hnotV⟩
        have hsph : dist (coordinateToEuclidean (Y q)) 0 = 2 * r :=
          mem_sphere.mp (d.frontierOnSphere q hfr)
        have hd1 : dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y p.1)) ≤
            Real.sqrt 3 * dist (Y q) (Y p.1) := thinSlab_euclidean_dist_le_sqrt3_fin3 (Y q) (Y p.1)
        have hsqrt3 : Real.sqrt 3 ≤ 2 := by
          have : (3 : ℝ) ≤ 2 ^ 2 := by norm_num
          exact Real.sqrt_le_iff.mpr ⟨by norm_num, this⟩
        have hx' : dist (Y q) (Y p.1) ≤ ρ := mem_closedBall.mp hx
        have htri := dist_triangle (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y p.1)) 0
        have hprod : Real.sqrt 3 * dist (Y q) (Y p.1) ≤ 2 * ρ :=
          mul_le_mul hsqrt3 hx' dist_nonneg (by norm_num)
        linarith only [hsph, hd1, hprod, htri, hinside]
    rw [heq]
    exact (d.isCompact_closure.image d.closedEmbedding.continuous).isClosed.inter isClosed_closedBall
  have hDistLe : ∀ a b : V₀, edist (XV a) (XV b) ≤ riemannianEDistOf g a b := by
    intro a b
    let instRB : RiemannianBundle (TangentSpace 𝓘(ℝ,ℂ) : V₀ → Type _) := ⟨g.toRiemannianMetric⟩
    exact edist_le_riemannianEDist_of_differential_bound (hSmoothXV.of_le (by simp))
      (fun z v => by
        change ‖mvfderiv 𝓘(ℝ,ℂ) XV z v‖ ≤ ‖v‖
        rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner]
        have heq : ⟪mvfderiv 𝓘(ℝ,ℂ) XV z v, mvfderiv 𝓘(ℝ,ℂ) XV z v⟫ = g.inner z v v := by
          rw [← hIso z v v]; rfl
        rw [heq]; rfl) a b
  have hCompact : ∀ (p : V₀) {ρ : ℝ}, 0 ≤ ρ →
      dist (coordinateToEuclidean (Y p.1)) 0 + ρ < 2 * r →
      IsCompact {q : V₀ | riemannianEDistOf g p q ≤ ENNReal.ofReal ρ} := by
    intro p ρ hρ hinside
    set R₀ : ℝ := dist (coordinateToEuclidean (Y p.1)) 0 + ρ
    let K : Set M := closure V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' closedBall 0 R₀
    have hKcomp : IsCompact K :=
      d.isCompact_closure.inter_right
        (isClosed_closedBall.preimage (coordinateToEuclidean.continuous.comp d.closedEmbedding.continuous))
    have hKsubV : K ⊆ (V₀ : Set M) := by
      intro q ⟨hqcl, hqball⟩
      by_contra hnotV
      have hfr : q ∈ frontier V := ⟨hqcl, by rw [d.openV.interior_eq]; exact hnotV⟩
      have hsph : dist (coordinateToEuclidean (Y q)) 0 = 2 * r :=
        mem_sphere.mp (d.frontierOnSphere q hfr)
      have hb : dist (coordinateToEuclidean (Y q)) 0 ≤ R₀ := mem_closedBall.mp hqball
      linarith only [hsph, hb, hinside]
    have hPreComp : IsCompact ((Subtype.val : V₀ → M) ⁻¹' K) := by
      have himg : (Subtype.val : V₀ → M) '' ((Subtype.val : V₀ → M) ⁻¹' K) = K :=
        image_preimage_eq_iff.mpr (by simpa [Subtype.range_coe_subtype] using hKsubV)
      exact (IsEmbedding.subtypeVal.isCompact_iff).mpr (by rw [himg]; exact hKcomp)
    have hSub : {q : V₀ | riemannianEDistOf g p q ≤ ENNReal.ofReal ρ} ⊆
        (Subtype.val : V₀ → M) ⁻¹' K := by
      intro q hq
      have hd1 : dist (XV p) (XV q) ≤ ρ := by
        have h1 : edist (XV p) (XV q) ≤ ENNReal.ofReal ρ := (hDistLe p q).trans hq
        rw [edist_dist, ENNReal.ofReal_le_ofReal_iff hρ] at h1
        exact h1
      have htri : dist (XV q) 0 ≤ dist (XV p) (XV q) + dist (XV p) 0 := by
        rw [dist_comm (XV p) (XV q)]; exact dist_triangle (XV q) (XV p) 0
      have hR₀ : dist (XV q) 0 ≤ R₀ := by
        change dist (XV q) 0 ≤ dist (XV p) 0 + ρ
        linarith only [hd1, htri]
      exact ⟨subset_closure q.2, mem_closedBall.mpr hR₀⟩
    exact hPreComp.of_isClosed_subset (intrinsic_surface_closed_ball_isClosed g p hρ) hSub
  -- Smoothness of `Subtype.val : (V₀, S) → M` and its local inverse on `V`.
  have hValSmooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (Subtype.val : V₀ → M) := by
    intro q
    rw [contMDiffAt_iff]
    refine ⟨continuous_subtype_val.continuousAt, ?_⟩
    let eV := chartAt ℂ q
    let eM := chartAt ℂ q.1
    have hqV : q ∈ eV.source := mem_chart_source ℂ q
    have hqM : q.1 ∈ eM.source := mem_chart_source ℂ q.1
    have hlift : RegularImmersionChart Y (otherHalfLiftOpenChart V₀ eV) :=
      fun y hy => hRegV q y hy
    have hmem : eV q ∈ ((otherHalfLiftOpenChart V₀ eV).symm.trans eM).source :=
      ⟨eV.map_source hqV, by
        change (eV.symm (eV q)).1 ∈ eM.source
        rw [eV.left_inv hqV]; exact hqM⟩
    have htr := regularImmersionChart_transition hlift (d.regular q.1) hmem
    refine (htr.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [eV.open_target.mem_nhds (eV.map_source hqV)] with w _
    rfl
  have hInvSmooth : ∀ q : V₀,
      ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞
        (fun m : M => if hm : m ∈ V then (⟨m, hm⟩ : V₀) else q) q.1 := by
    intro q
    let invM : M → V₀ := fun m => if hm : m ∈ V then (⟨m, hm⟩ : V₀) else q
    have hinv_eq : ∀ x : V₀, invM x.1 = x := fun x => by
      have hxV : x.1 ∈ V := x.2
      simp only [invM, hxV, ↓reduceDIte]
    have hcont : ContinuousAt invM q.1 := by
      rw [continuousAt_def]
      intro U hU
      rw [_root_.mem_nhds_iff] at hU ⊢
      obtain ⟨W, hWU, hWopen, hqW⟩ := hU
      rw [hinv_eq q] at hqW
      refine ⟨(Subtype.val : V₀ → M) '' W, ?_,
        IsOpen.isOpenMap_subtype_val d.openV W hWopen, ⟨q, hqW, rfl⟩⟩
      rintro m ⟨x, hxW, rfl⟩
      show invM x.1 ∈ U
      rw [hinv_eq x]
      exact hWU hxW
    rw [contMDiffAt_iff]
    refine ⟨hcont, ?_⟩
    let eV := chartAt ℂ q
    let eM := chartAt ℂ q.1
    have hqV : q ∈ eV.source := mem_chart_source ℂ q
    have hqM : q.1 ∈ eM.source := mem_chart_source ℂ q.1
    have hinv_q : (if hm : q.1 ∈ V then (⟨q.1, hm⟩ : V₀) else q) = q := hinv_eq q
    have hlift : RegularImmersionChart Y (otherHalfLiftOpenChart V₀ eV) :=
      fun y hy => hRegV q y hy
    have hmem : eM q.1 ∈ (eM.symm.trans (otherHalfLiftOpenChart V₀ eV)).source :=
      ⟨eM.map_source hqM, by
        change eM.symm (eM q.1) ∈ (otherHalfLiftOpenChart V₀ eV).source
        rw [eM.left_inv hqM]
        exact ⟨q, hqV, rfl⟩⟩
    have htr := regularImmersionChart_transition (d.regular q.1) hlift hmem
    refine (htr.congr_of_eventuallyEq ?_).contDiffWithinAt
    have hopen : IsOpen ((eM.symm.trans (otherHalfLiftOpenChart V₀ eV)).source) :=
      (eM.symm.trans (otherHalfLiftOpenChart V₀ eV)).open_source
    filter_upwards [hopen.mem_nhds hmem] with w hw
    obtain ⟨x, _, hxeq⟩ := hw.2
    have hmemV : eM.symm w ∈ V := hxeq ▸ x.2
    have hmemV₀ : eM.symm w ∈ V₀ := hmemV
    change (chartAt ℂ (if hm : q.1 ∈ V then (⟨q.1, hm⟩ : V₀) else q))
        (if hm : eM.symm w ∈ V then (⟨eM.symm w, hm⟩ : V₀) else q) =
      (if hm : eM.symm w ∈ V₀ then eV ⟨eM.symm w, hm⟩ else 0)
    simp only [hinv_q, hmemV, hmemV₀, ↓reduceDIte]
    rfl
  -- Intrinsic distance agreement via `gM` on `M` and `edist_comp_le_riemannianCurveELength_of_bound_on_path`.
  let X : M → SurfaceEuclideanSpace := coordinateToEuclidean ∘ Y
  have hXsmInf : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) ∞ X := thinSlabDiskEuclideanSmoothInf d
  have hXimmMF : ∀ a : M, Function.Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) X a) :=
    thinSlab_mfderiv_injective_of_regular (thinSlabDiskEuclideanSmooth d) d.regular
  let gM : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M :=
    (euclideanMetric (E := SurfaceEuclideanSpace)).pullback X hXsmInf hXimmMF
  have hEdistAgree : ∀ (p : V₀) {ρ : ℝ}, 0 < ρ →
      dist (coordinateToEuclidean (Y p.1)) 0 + ρ < 2 * r →
      ∀ q : V₀,
        riemannianEDistOf g p q < ENNReal.ofReal ρ ↔
          let _ : T3Space M := d.closedEmbedding.isEmbedding.t3Space
          @edist M (euclideanImmersionEMetricSpace (coordinateToEuclidean ∘ Y)
            (thinSlabDiskEuclideanSmooth d) (thinSlabDiskEuclideanImmersion d)).toEDist
            p.1 q.1 < ENNReal.ofReal ρ := by
    intro p ρ hρ hinside q
    let instT3 : T3Space M := d.closedEmbedding.isEmbedding.t3Space
    have hEqGM : @edist M (euclideanImmersionEMetricSpace X
        (thinSlabDiskEuclideanSmooth d) (thinSlabDiskEuclideanImmersion d)).toEDist p.1 q.1 =
        riemannianEDistOf gM p.1 q.1 := rfl
    change riemannianEDistOf g p q < ENNReal.ofReal ρ ↔ riemannianEDistOf gM p.1 q.1 < ENNReal.ofReal ρ
    constructor
    · -- Forward: push a C¹ curve in `(V₀, g)` to `(M, gM)` via `Subtype.val`.
      intro hlt
      let _ : RiemannianBundle (TangentSpace 𝓘(ℝ,ℂ) : V₀ → Type _) := ⟨g.toRiemannianMetric⟩
      obtain ⟨γ, hγ0, hγ1, hγC1, hpathLen⟩ := exists_lt_of_riemannianEDist_lt hlt
      rw [← riemannianCurveELength_eq_pathELength g] at hpathLen
      let γM : ℝ → M := Subtype.val ∘ γ
      have hγM_C1 : ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) 1 γM (Icc 0 1) :=
        (hValSmooth.of_le (by simp)).comp_contMDiffOn hγC1
      have hlen_eq : riemannianCurveELength gM γM 0 1 = riemannianCurveELength g γ 0 1 := by
        unfold riemannianCurveELength
        rw [← restrict_Ioo_eq_restrict_Icc]
        refine MeasureTheory.lintegral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        have hmem : Icc (0 : ℝ) 1 ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
        have hγt : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ t :=
          (hγC1 t ⟨ht.1.le, ht.2.le⟩).contMDiffAt hmem |>.mdifferentiableAt one_ne_zero
        have hγMt : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γM t :=
          (hγM_C1 t ⟨ht.1.le, ht.2.le⟩).contMDiffAt hmem |>.mdifferentiableAt one_ne_zero
        have h1 : mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) X (γM t)
            (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γM t 1) =
            mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) XV (γ t)
              (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ t 1) := by
          have hc1 := mfderiv_comp t ((hXsmInf (γM t)).mdifferentiableAt (by simp)) hγMt
          have hc2 := mfderiv_comp t ((hSmoothXV (γ t)).mdifferentiableAt (by simp)) hγt
          have hfun : (X ∘ γM : ℝ → SurfaceEuclideanSpace) = XV ∘ γ := rfl
          have hL := congrArg (fun L => L (1 : ℝ)) hc1
          have hR := congrArg (fun L => L (1 : ℝ)) hc2
          rw [hfun] at hL
          exact hL.symm.trans hR
        unfold riemannianCurveSpeed
        congr 2
        change ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) X (γM t) (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γM t 1),
          mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) X (γM t) (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γM t 1)⟫ =
          ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) XV (γ t) (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ t 1),
          mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) XV (γ t) (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ t 1)⟫
        rw [h1]
      have hle : riemannianEDistOf gM p.1 q.1 ≤ riemannianCurveELength gM γM 0 1 := by
        rw [riemannianCurveELength_eq_pathELength gM]
        let _ : RiemannianBundle (TangentSpace 𝓘(ℝ,ℂ) : M → Type _) := ⟨gM.toRiemannianMetric⟩
        have h0 : γM 0 = p.1 := congrArg Subtype.val hγ0
        have h1 : γM 1 = q.1 := congrArg Subtype.val hγ1
        exact Manifold.riemannianEDist_le_pathELength hγM_C1 h0 h1 zero_le_one
      exact hle.trans_lt (hlen_eq ▸ hpathLen)
    · -- Reverse: a C¹ curve in `(M, gM)` of length `< ρ` stays in `B_ρ(X p.1) ⊂ B_{2r}(0)`, hence in `V`.
      intro hlt
      let _ : RiemannianBundle (TangentSpace 𝓘(ℝ,ℂ) : M → Type _) := ⟨gM.toRiemannianMetric⟩
      obtain ⟨γM, hγM0, hγM1, hγM_C1, hpathLen⟩ := exists_lt_of_riemannianEDist_lt hlt
      rw [← riemannianCurveELength_eq_pathELength gM] at hpathLen
      have hdist_lt : ∀ t ∈ Icc (0 : ℝ) 1, dist (X (γM t)) (X p.1) < ρ := by
        intro t ht
        have hdisp := edist_comp_le_riemannianCurveELength_of_bound_on_path gM isOpen_univ
          (hXsmInf.contMDiffOn.of_le (by simp)) ht.1
          (hγM_C1.mono (Icc_subset_Icc_right ht.2)) (mapsTo_univ _ _) (C := 1) (by
            intro u _ v
            simp only [NNReal.coe_one, one_mul]
            let w : SurfaceEuclideanSpace := mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) X (γM u) v
            change ‖w‖ ≤ Real.sqrt (⟪w, w⟫)
            rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg w)])
        have hmono : riemannianCurveELength gM γM 0 t ≤ riemannianCurveELength gM γM 0 1 := by
          unfold riemannianCurveELength
          exact MeasureTheory.lintegral_mono_set (Icc_subset_Icc_right ht.2)
        have hlt' : edist (X (γM 0)) (X (γM t)) < ENNReal.ofReal ρ := by
          simp only [ENNReal.coe_one, one_mul] at hdisp
          exact (hdisp.trans hmono).trans_lt hpathLen
        rw [hγM0, edist_comm, edist_dist] at hlt'
        exact (ENNReal.ofReal_lt_ofReal_iff hρ).mp hlt'
      have hγV : ∀ t ∈ Icc (0 : ℝ) 1, γM t ∈ V := by
        have hno_fr : ∀ t ∈ Icc (0 : ℝ) 1, γM t ∉ frontier V := by
          intro t ht hfr
          have hsph : dist (X (γM t)) 0 = 2 * r := mem_sphere.mp (d.frontierOnSphere _ hfr)
          have htri := dist_triangle (X (γM t)) (X p.1) 0
          have hd := hdist_lt t ht
          change dist (X p.1) 0 + ρ < 2 * r at hinside
          linarith only [hsph, htri, hd, hinside]
        let S₀ : Set (Icc (0 : ℝ) 1) := {u | γM u.1 ∈ V}
        have hcont : Continuous (fun u : Icc (0 : ℝ) 1 => γM u.1) :=
          continuousOn_iff_continuous_domRestrict.mp hγM_C1.continuousOn
        have hclopen : IsClopen S₀ := by
          refine ⟨?_, d.openV.preimage hcont⟩
          have heq : S₀ = {u : Icc (0 : ℝ) 1 | γM u.1 ∈ closure V} := by
            ext u; constructor
            · exact fun h => subset_closure h
            · intro hcl; by_contra hnot
              exact hno_fr u.1 u.2 ⟨hcl, by rw [d.openV.interior_eq]; exact hnot⟩
          rw [heq]; exact isClosed_closure.preimage hcont
        have instConn : ConnectedSpace (Icc (0 : ℝ) 1) :=
          Subtype.connectedSpace ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩, isPreconnected_Icc⟩
        have hall : S₀ = univ :=
          hclopen.eq_univ ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩, by simp [S₀, hγM0]⟩
        intro t ht
        have : (⟨t, ht⟩ : Icc (0 : ℝ) 1) ∈ S₀ := by rw [hall]; trivial
        exact this
      let γV : ℝ → V₀ := fun t => if ht : γM t ∈ V then ⟨γM t, ht⟩ else p
      have hγV_val : ∀ t ∈ Icc (0 : ℝ) 1, (γV t).1 = γM t := fun t ht => by
        simp only [γV, hγV t ht, ↓reduceDIte]
      have hγV0 : γV 0 = p := Subtype.ext ((hγV_val 0 (left_mem_Icc.mpr zero_le_one)).trans hγM0)
      have hγV1 : γV 1 = q := Subtype.ext ((hγV_val 1 (right_mem_Icc.mpr zero_le_one)).trans hγM1)
      have hγV_C1 : ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) 1 γV (Icc 0 1) := by
        intro t ht
        let invt : M → V₀ := fun m => if hm : m ∈ V then ⟨m, hm⟩ else γV t
        have hinv_t : ContMDiffWithinAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) 1 invt univ (γM t) := by
          rw [← hγV_val t ht]
          exact ((hInvSmooth (γV t)).of_le (by simp)).contMDiffWithinAt
        have hcomp : ContMDiffWithinAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) 1 (invt ∘ γM) (Icc 0 1) t :=
          hinv_t.comp t (hγM_C1 t ht) (mapsTo_univ _ _)
        refine hcomp.congr (fun u hu => ?_) ?_
        · change γV u = invt (γM u)
          simp only [invt, γV, hγV u hu, ↓reduceDIte]
        · change γV t = invt (γM t)
          simp only [invt, γV, hγV t ht, ↓reduceDIte]
      have hlen_eq : riemannianCurveELength g γV 0 1 = riemannianCurveELength gM γM 0 1 := by
        unfold riemannianCurveELength
        rw [← restrict_Ioo_eq_restrict_Icc]
        refine MeasureTheory.lintegral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        have hmem : Icc (0 : ℝ) 1 ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
        have hγVt : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γV t :=
          (hγV_C1 t ⟨ht.1.le, ht.2.le⟩).contMDiffAt hmem |>.mdifferentiableAt one_ne_zero
        have hγMt : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γM t :=
          (hγM_C1 t ⟨ht.1.le, ht.2.le⟩).contMDiffAt hmem |>.mdifferentiableAt one_ne_zero
        have hlocEq : (XV ∘ γV : ℝ → SurfaceEuclideanSpace) =ᶠ[𝓝 t] X ∘ γM := by
          filter_upwards [hmem] with u hu
          change X (γV u).1 = X (γM u)
          rw [hγV_val u hu]
        have h1 : (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) XV (γV t)
            (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γV t 1) : SurfaceEuclideanSpace) =
            (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) X (γM t)
              (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γM t 1) : SurfaceEuclideanSpace) := by
          have hc1 := mfderiv_comp t ((hSmoothXV (γV t)).mdifferentiableAt (by simp)) hγVt
          have hc2 := mfderiv_comp t ((hXsmInf (γM t)).mdifferentiableAt (by simp)) hγMt
          have hL := congrArg (fun L => L (1 : ℝ)) hc1
          have hR := congrArg (fun L => L (1 : ℝ)) hc2
          have hmfEq : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,SurfaceEuclideanSpace) (XV ∘ γV) t =
              mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,SurfaceEuclideanSpace) (X ∘ γM) t := hlocEq.mfderiv_eq
          rw [hmfEq] at hL
          exact hL.symm.trans hR
        unfold riemannianCurveSpeed
        congr 2
        exact congrArg (fun w : SurfaceEuclideanSpace => ⟪w, w⟫) h1
      have hle : riemannianEDistOf g p q ≤ riemannianCurveELength g γV 0 1 := by
        rw [riemannianCurveELength_eq_pathELength g]
        let _ : RiemannianBundle (TangentSpace 𝓘(ℝ,ℂ) : V₀ → Type _) := ⟨g.toRiemannianMetric⟩
        exact Manifold.riemannianEDist_le_pathELength hγV_C1 hγV0 hγV1 zero_le_one
      exact hle.trans_lt (hlen_eq ▸ hpathLen)
  exact ⟨T, S, N, hManC, hManR, hSigma, hPreconn, hT2TB, g, hEmbYV, hSmoothYV, hIso,
    hRegV, hMinV, hConfV, hN_cont, hN_unit, hN_perp, hCurvEq, hProper, hCompact, hEdistAgree⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.thin_slab_euclidean_packing_pigeonhole
#print axioms TwoAxisHelicoid.thin_slab_conformal_disk_structure
