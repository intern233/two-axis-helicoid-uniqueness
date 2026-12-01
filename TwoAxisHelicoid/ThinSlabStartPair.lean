import TwoAxisHelicoid.ThinSlabDiskCurvature
import TwoAxisHelicoid.MetricCurvaturePointPicking
import TwoAxisHelicoid.MinimalSurfaceCurvatureScale

/-!
# Thin-slab curvature estimate, Wave 0.2: starting blow-up pair (Lemma 4.1)

For a vertically normalized embedded minimal disk `V` in `B_{2r}(0)` with frontier on `∂B_{2r}(0)`
and lying in the slab `{|Y q 2| ≤ β₀ r}`:

* `ThinSlabVerticalDisk`: bundles the geometric hypotheses of
  `VerticalThinSlabEmbeddedMinimalDiskEstimate` for one disk `(M, Y, V, r, β₀)`.
* `ThinSlabBlowupPair`: a point `z ∈ V` with scale `s > 0` satisfying the CM IV (III.2.1)/(III.1.1)
  curvature-scale control `surfaceCurvatureScale Y z = C₁ / s` and
  `surfaceCurvatureScale Y w ≤ 2 * surfaceCurvatureScale Y z` on `V ∩ B̄_{C s}(z)`.
* `thin_slab_start_pair` (cm4 Lemma 4.1): if `p ∈ V` has `dist (X p) 0 < r / 50` and
  `K / r < surfaceCurvatureScale Y p` (with `K ≥ 16 * C * C₁`), then `V` contains a blow-up pair
  `(z, s)` with `dist (X z) (X p) ≤ r / 4`, hence `dist (X z) 0 < 5 * r / 4`, and `C * s ≤ r / 16`.
* `thin_slab_hs_bound_of_curvature_scale`: translates a bound on `surfaceCurvatureScale Y p` back
  to the Hilbert--Schmidt bound `‖N u‖² + ‖N v‖² ≤ (√2 * B)²` required by
  `VerticalThinSlabEmbeddedMinimalDiskEstimate`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Metric Matrix Topology
open scoped Matrix RealInnerProductSpace ContDiff Manifold

/-- A vertically normalized embedded minimal disk in a thin two-sided slab, bundling the
hypotheses of `VerticalThinSlabEmbeddedMinimalDiskEstimate`. -/
structure ThinSlabVerticalDisk (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℝ,ℂ) ∞ M] (Y : M → Fin 3 → ℝ) (V : Set M) (r β₀ : ℝ) : Prop where
  r_pos : 0 < r
  β₀_pos : 0 < β₀
  closedEmbedding : IsClosedEmbedding Y
  regular : ∀ p, RegularImmersionChart Y (chartAt ℂ p)
  minimal : ∀ p, coordinateMeanCurvature (Y ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p) = 0
  openV : IsOpen V
  mapsTo : MapsTo (coordinateToEuclidean ∘ Y) V (ball 0 (2 * r))
  frontierOnSphere : ∀ q ∈ frontier V, (coordinateToEuclidean ∘ Y) q ∈ sphere 0 (2 * r)
  transverse : ∀ q ∈ frontier V, ∃ a : M, q ∈ (chartAt ℂ a).source ∧ ∃ v : ℂ,
    ⟪coordinateToEuclidean (fderiv ℝ (Y ∘ (chartAt ℂ a).symm) ((chartAt ℂ a) q) v),
      -(coordinateToEuclidean ∘ Y) q⟫ ≠ 0
  closedDisk : ∃ H : closedBall (0:ℂ) 1 ≃ₜ closure V, ∀ z, z.1 ∈ ball (0:ℂ) 1 ↔ (H z).1 ∈ V
  slab : ∀ q ∈ closure V, |Y q 2| ≤ β₀ * r

/-- The closure of a thin-slab disk is compact. -/
theorem ThinSlabVerticalDisk.isCompact_closure {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀) : IsCompact (closure V) := by
  obtain ⟨H, -⟩ := d.closedDisk
  have hcomp : IsCompact (univ : Set (closure V)) := by
    have : (univ : Set (closure V)) = range H := H.surjective.range_eq.symm
    rw [this]
    have : CompactSpace (closedBall (0:ℂ) 1) := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
    exact isCompact_range H.continuous
  simpa using hcomp.image continuous_subtype_val

/-- Every point of `closure V` inside `ball 0 (2 * r)` belongs to `V`. -/
theorem ThinSlabVerticalDisk.mem_V_of_mem_closure_of_dist_lt {M : Type} [TopologicalSpace M]
    [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ} {V : Set M}
    {r β₀ : ℝ} (d : ThinSlabVerticalDisk M Y V r β₀) {q : M} (hq : q ∈ closure V)
    (hdist : dist (coordinateToEuclidean (Y q)) 0 < 2 * r) : q ∈ V := by
  by_contra hnot
  have hfr : q ∈ frontier V := ⟨hq, by rw [d.openV.interior_eq]; exact hnot⟩
  have hsph : dist (coordinateToEuclidean (Y q)) 0 = 2 * r := mem_sphere.mp (d.frontierOnSphere q hfr)
  linarith

/-- A blow-up pair `(z, s)` inside a thin-slab disk `V`, satisfying CM IV (III.2.1)/(III.1.1)
for constants `C, C₁`. -/
structure ThinSlabBlowupPair {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M]
    (Y : M → Fin 3 → ℝ) (V : Set M) (C C₁ : ℝ) (z : M) (s : ℝ) : Prop where
  memV : z ∈ V
  s_pos : 0 < s
  scale_eq : surfaceCurvatureScale Y z = C₁ / s
  controlled : ∀ w ∈ V, dist (coordinateToEuclidean (Y w)) (coordinateToEuclidean (Y z)) ≤ C * s →
    surfaceCurvatureScale Y w ≤ 2 * surfaceCurvatureScale Y z

/-- **cm4 Lemma 4.1 (starting blow-up pair from high curvature near the center).**
If `p ∈ V` has `dist (X p) 0 < r / 50` and `K / r < surfaceCurvatureScale Y p`, where
`K ≥ 16 * C * C₁` (`0 < C`, `0 < C₁`), then `V` contains a blow-up pair `(z, s)` with
`dist (X z) (X p) ≤ r / 4` (hence `dist (X z) 0 < 5 * r / 4`), `C * s ≤ r / 16`, and
`s ≤ 8 * C₁ * r / K`. -/
theorem thin_slab_start_pair {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ C C₁ K : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀) {p : M} (hp : p ∈ V)
    (hnear : dist (coordinateToEuclidean (Y p)) 0 < r / 50)
    (hC : 0 < C) (hC₁ : 0 < C₁) (hK : 16 * C * C₁ ≤ K)
    (hlarge : K / r < surfaceCurvatureScale Y p) :
    ∃ (z : M) (s : ℝ),
      ThinSlabBlowupPair Y V C C₁ z s ∧
      dist (coordinateToEuclidean (Y z)) (coordinateToEuclidean (Y p)) ≤ r / 4 ∧
      dist (coordinateToEuclidean (Y z)) 0 < 5 * r / 4 ∧
      C * s ≤ r / 16 ∧
      s ≤ 8 * C₁ * r / K := by
  let X : M → SurfaceEuclideanSpace := coordinateToEuclidean ∘ Y
  have hXemb : IsClosedEmbedding X :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toHomeomorph.isClosedEmbedding.comp
      d.closedEmbedding
  let _ : MetricSpace M := hXemb.isEmbedding.comapMetricSpace X
  have hdist_eq (a b : M) : dist a b = dist (X a) (X b) := rfl
  let R : ℝ := r / 8
  have hR : 0 < R := by dsimp [R]; linarith [d.r_pos]
  -- Every point of `closure V` within `2 * R = r / 4` of `p` lies in `V`.
  have hsubV : ∀ q ∈ closure V, dist (X q) (X p) ≤ 2 * R → q ∈ V := by
    intro q hq hdist
    apply d.mem_V_of_mem_closure_of_dist_lt hq
    have htri := dist_triangle (X q) (X p) 0
    change dist (X p) 0 < r / 50 at hnear
    change dist (X q) 0 < 2 * r
    dsimp [R] at hdist
    linarith [d.r_pos]
  -- Work inside the subtype `closure V` with the induced metric.
  let p' : closure V := ⟨p, subset_closure hp⟩
  have hball_compact : IsCompact (closedBall p' (2 * R)) := by
    have hpre : closedBall p' (2 * R) = (X ∘ Subtype.val) ⁻¹' closedBall (X p) (2 * R) := by
      ext ⟨q, hq⟩
      simp [p', mem_closedBall, Subtype.dist_eq, hdist_eq]
    rw [hpre]
    have : CompactSpace (closure V) := isCompact_iff_compactSpace.mp d.isCompact_closure
    exact (isClosed_closedBall.preimage (hXemb.continuous.comp continuous_subtype_val)).isCompact
  have hκcont : Continuous (fun q : closure V => surfaceCurvatureScale Y q.1) :=
    (surfaceCurvatureScale_continuous d.regular d.minimal).comp continuous_subtype_val
  have hKpos : 0 < K := lt_of_lt_of_le (by positivity) hK
  have hκp_pos : 0 < surfaceCurvatureScale Y p' := lt_trans (div_pos hKpos d.r_pos) hlarge
  obtain ⟨z', ρ, hρpos, hρR, hinside, hscale, hκz_pos, hbound⟩ :=
    compact_ball_linear_point_selection hR hball_compact hκcont.continuousOn hκp_pos
  have hz'in : dist (X z'.1) (X p) ≤ 2 * R := by
    have := hinside (mem_closedBall_self hρpos.le)
    simpa only [mem_closedBall, Subtype.dist_eq, hdist_eq] using this
  have hzV : z'.1 ∈ V := hsubV z'.1 z'.2 hz'in
  set s : ℝ := C₁ / surfaceCurvatureScale Y z'.1 with hs_def
  have hs_pos : 0 < s := div_pos hC₁ hκz_pos
  have hprod : K / 8 < ρ * surfaceCurvatureScale Y z'.1 := by
    have h1 : R * (K / r) < R * surfaceCurvatureScale Y p' :=
      mul_lt_mul_of_pos_left hlarge hR
    have h2 : R * (K / r) = K / 8 := by
      dsimp [R]
      field_simp [d.r_pos.ne']
    linarith [hscale]
  have hCs_lt : C * s < ρ / 2 := by
    have h1 : C * C₁ ≤ K / 16 := by linarith
    have h2 : C * C₁ < (ρ / 2) * surfaceCurvatureScale Y z'.1 := by linarith
    rw [hs_def, ← mul_div_assoc, div_lt_iff₀ hκz_pos]
    exact h2
  have hCs_le : C * s ≤ r / 16 := by
    dsimp [R] at hρR
    linarith
  have hs_le : s ≤ 8 * C₁ * r / K := by
    have h1 : K / 8 < R * surfaceCurvatureScale Y z'.1 := by
      have : ρ * surfaceCurvatureScale Y z'.1 ≤ R * surfaceCurvatureScale Y z'.1 :=
        mul_le_mul_of_nonneg_right hρR hκz_pos.le
      linarith
    have h2 : K < r * surfaceCurvatureScale Y z'.1 := by
      dsimp [R] at h1
      linarith
    rw [hs_def, div_le_div_iff₀ hκz_pos hKpos]
    nlinarith [hC₁, h2]
  have hdist_z0 : dist (X z'.1) 0 < 5 * r / 4 := by
    have htri := dist_triangle (X z'.1) (X p) 0
    change dist (X p) 0 < r / 50 at hnear
    dsimp [R] at hz'in
    linarith [d.r_pos]
  refine ⟨z'.1, s, ?_, ?_, hdist_z0, hCs_le, hs_le⟩
  · refine ⟨hzV, hs_pos, ?_, ?_⟩
    · rw [hs_def, div_div_cancel₀ hC₁.ne']
    · intro w hw hdist
      have hdist' : dist (⟨w, subset_closure hw⟩ : closure V) z' ≤ ρ := by
        change dist (X w) (X z'.1) ≤ ρ
        change dist (X w) (X z'.1) ≤ C * s at hdist
        linarith
      exact hbound ⟨w, subset_closure hw⟩ hdist'
  · change dist (X z'.1) (X p) ≤ r / 4
    dsimp [R] at hz'in
    linarith

/-- Translates a pointwise `surfaceCurvatureScale` bound into the squared Hilbert--Schmidt bound
required by `VerticalThinSlabEmbeddedMinimalDiskEstimate`. -/
theorem thin_slab_hs_bound_of_curvature_scale {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {p : M} {B : ℝ} (hscale : surfaceCurvatureScale Y p ≤ B) :
    let e := chartAt ℂ p
    let D := fderiv ℝ (Y ∘ e.symm) (e p)
    let N := fderiv ℝ (euclideanUnitChartNormal (Y ∘ e.symm)) (e p)
    ∀ u v : ℂ, D u ⬝ᵥ D u = 1 → D v ⬝ᵥ D v = 1 → D u ⬝ᵥ D v = 0 →
      ‖N u‖ ^ 2 + ‖N v‖ ^ 2 ≤ (2 * B) ^ 2 := by
  intro e D N u v uu vv _
  have hz : e p ∈ e.target := e.map_source (mem_chart_source ℂ p)
  have hhs := minimal_chart_squared_shape_norm (regular p) hz (minimal p) uu vv
  change ‖N u‖ ^ 2 + ‖N v‖ ^ 2 = -2 * chartGaussianCurvature (Y ∘ e.symm) (e p) at hhs
  have hnonneg : 0 ≤ -chartGaussianCurvature (Y ∘ e.symm) (e p) :=
    neg_nonneg.mpr (regular_minimal_chart_gaussian_nonpositive (regular p) hz (minimal p))
  have hsq : -chartGaussianCurvature (Y ∘ e.symm) (e p) = surfaceCurvatureScale Y p ^ 2 := by
    unfold surfaceCurvatureScale chartCurvatureScale
    exact (Real.sq_sqrt hnonneg).symm
  rw [hhs, show -2 * chartGaussianCurvature (Y ∘ e.symm) (e p) =
      2 * (-chartGaussianCurvature (Y ∘ e.symm) (e p)) by ring, hsq]
  have h1 : surfaceCurvatureScale Y p ^ 2 ≤ B ^ 2 :=
    pow_le_pow_left₀ (surfaceCurvatureScale_nonnegative Y p) hscale 2
  nlinarith [sq_nonneg B]

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.ThinSlabVerticalDisk.isCompact_closure
#print axioms TwoAxisHelicoid.thin_slab_start_pair
#print axioms TwoAxisHelicoid.thin_slab_hs_bound_of_curvature_scale
