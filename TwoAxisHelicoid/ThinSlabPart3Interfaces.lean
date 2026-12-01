import TwoAxisHelicoid.ThinSlabStartPair
import TwoAxisHelicoid.ThinSlabBallComponents
import TwoAxisHelicoid.ProperImmersionCompleteness
import TwoAxisHelicoid.ThinSlabUTSBasics
import TwoAxisHelicoid.ThinSlabUTSWindow
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Metric.ConnectedComponentDistance

/-!
# Thin-slab CM IV Part III interfaces and intrinsic disk geometry (D1, D4/D5, E0)

Establishes the intrinsic Riemannian metric and ball geometry on any `ThinSlabVerticalDisk`
(without assuming `[PreconnectedSpace M]`), and formulates the clean, non-circular
statement-first Lean interfaces connecting CM IV Part III to:

* `ThinSlabPairIII11`: CM IV `(III.1.1')` intrinsic blow-up pair (supporting arbitrary `R₁ ≥ 8`);
* `ThinSlabThmII22Data`: **Nodes D1 + D2/D3** (CM IV Thm II.2.2);
* `ThinSlabPropII13Data`: **Nodes D4 + D5** (CM IV Prop II.1.3, with Caveat C2 & nesting);
* `ThinSlabPStarData`: **Node E0** (CM IV Prop I.0.11 / `(P★)`, Direct T5 Bypass form).
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Metric Matrix Topology Filter MeasureTheory Bundle Manifold
open DifferentialGeometry
open scoped Matrix RealInnerProductSpace ContDiff Manifold ENNReal

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-! ## Intrinsic Riemannian metric and balls on `ThinSlabVerticalDisk` -/

/-- Smoothness (`C¹`) of `coordinateToEuclidean ∘ Y` on any `ThinSlabVerticalDisk`. -/
theorem thinSlabEuclideanSmooth {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀) :
    ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) 1 (coordinateToEuclidean ∘ Y) := by
  intro p
  rw [contMDiffAt_iff]
  refine ⟨(coordinateToEuclidean.continuous.comp d.closedEmbedding.continuous).continuousAt, ?_⟩
  have hp : (chartAt ℂ p) p ∈ (chartAt ℂ p).target := (chartAt ℂ p).map_source (mem_chart_source ℂ p)
  have hsm : ContDiffAt ℝ ∞ (Y ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p) := (d.regular p _ hp).1
  have hcomp : ContDiffAt ℝ 1 (coordinateToEuclidean ∘ Y ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p) :=
    (coordinateToEuclidean.contDiff.contDiffAt.comp _ hsm).of_le (by simp)
  simpa [writtenInExtChartAt, extChartAt, modelWithCornersSelf_coe, Function.comp_assoc] using
    hcomp.contDiffWithinAt

/-- Injectivity of `mvfderiv` for `coordinateToEuclidean ∘ Y` on any `ThinSlabVerticalDisk`. -/
theorem thinSlabEuclideanImmersion {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀) (p : M) :
    Function.Injective (mvfderiv 𝓘(ℝ,ℂ) (coordinateToEuclidean ∘ Y) p) := by
  have hsm := thinSlabEuclideanSmooth d p
  have hp : (chartAt ℂ p) p ∈ (chartAt ℂ p).target := (chartAt ℂ p).map_source (mem_chart_source ℂ p)
  have hreg := d.regular p _ hp
  have hmd : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p :=
    hsm.mdifferentiableAt one_ne_zero
  have hmf : mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p =
      (tangentSpaceCastModel 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean (Y p))).symm.toContinuousLinearMap.comp
        ((fderiv ℝ (coordinateToEuclidean ∘ Y ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p)).comp
          (tangentSpaceCastModel 𝓘(ℝ,ℂ) p).toContinuousLinearMap) := by
    simp [mfderiv, hmd, writtenInExtChartAt, extChartAt, Function.comp_assoc]; rfl
  have hfd : fderiv ℝ (coordinateToEuclidean ∘ Y ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p) =
      coordinateToEuclidean.comp
        (fderiv ℝ (Y ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p)) :=
    (coordinateToEuclidean.hasFDerivAt.comp _
      (hreg.1.differentiableAt (by simp)).hasFDerivAt).fderiv
  have hcoord_inj : Function.Injective coordinateToEuclidean :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.injective
  have hmf_inj : Function.Injective
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p) := by
    rw [hmf, hfd]
    exact (tangentSpaceCastModel 𝓘(ℝ,SurfaceEuclideanSpace) _).symm.injective.comp
      ((hcoord_inj.comp hreg.2).comp (tangentSpaceCastModel 𝓘(ℝ,ℂ) p).injective)
  exact (NormedSpace.fromTangentSpace (𝕜 := ℝ) (coordinateToEuclidean (Y p))).injective.comp hmf_inj

/-- The canonical induced intrinsic `EMetricSpace` on `M` from `ThinSlabVerticalDisk`. -/
@[instance_reducible] def thinSlabIntrinsicEMetric {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀) : EMetricSpace M := by
  let instT3 : T3Space M := d.closedEmbedding.isEmbedding.t3Space
  exact euclideanImmersionEMetricSpace (coordinateToEuclidean ∘ Y)
    (thinSlabEuclideanSmooth d) (thinSlabEuclideanImmersion d)

/-- The intrinsic Riemannian extended distance on a `ThinSlabVerticalDisk`. -/
def thinSlabIntrinsicEDist {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀) (p q : M) : ℝ≥0∞ :=
  @edist M (thinSlabIntrinsicEMetric d).toEDist p q

/-- The open intrinsic ball `{q | d_Σ(z, q) < ρ}`. -/
def thinSlabIntrinsicOpenBall {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀) (z : M) (ρ : ℝ) : Set M :=
  {q : M | thinSlabIntrinsicEDist d z q < ENNReal.ofReal ρ}

/-- The closed intrinsic ball `{q | d_Σ(z, q) ≤ ρ}`. -/
def thinSlabIntrinsicClosedBall {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀) (z : M) (ρ : ℝ) : Set M :=
  {q : M | thinSlabIntrinsicEDist d z q ≤ ENNReal.ofReal ρ}

/-- Extrinsic ball component `Σ_{y, ρ} = connectedComponentIn (V ∩ X⁻¹(ball (X y) ρ)) y`. -/
def thinSlabExtrinsicBallComponent {M : Type} [TopologicalSpace M]
    (Y : M → Fin 3 → ℝ) (V : Set M) (y : M) (ρ : ℝ) : Set M :=
  connectedComponentIn (V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (coordinateToEuclidean (Y y)) ρ) y

theorem thinSlabIntrinsicEDist_self {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀) (p : M) :
    thinSlabIntrinsicEDist d p p = 0 := by
  let instEM : EMetricSpace M := thinSlabIntrinsicEMetric d
  exact edist_self p

theorem thinSlabIntrinsicEDist_comm {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀) (p q : M) :
    thinSlabIntrinsicEDist d p q = thinSlabIntrinsicEDist d q p := by
  let instEM : EMetricSpace M := thinSlabIntrinsicEMetric d
  exact edist_comm p q

theorem thinSlabIntrinsicEDist_triangle {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀) (p q w : M) :
    thinSlabIntrinsicEDist d p w ≤ thinSlabIntrinsicEDist d p q + thinSlabIntrinsicEDist d q w := by
  let instEM : EMetricSpace M := thinSlabIntrinsicEMetric d
  exact edist_triangle p q w

theorem edist_le_thinSlabIntrinsicEDist {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀) (p q : M) :
    edist (coordinateToEuclidean (Y p)) (coordinateToEuclidean (Y q)) ≤
      thinSlabIntrinsicEDist d p q := by
  let instT3 : T3Space M := d.closedEmbedding.isEmbedding.t3Space
  let instRB : RiemannianBundle (TangentSpace 𝓘(ℝ,ℂ) : M → Type _) :=
    ⟨(euclideanImmersionMetric (coordinateToEuclidean ∘ Y)
      (thinSlabEuclideanSmooth d) (thinSlabEuclideanImmersion d)).toRiemannianMetric⟩
  exact edist_le_riemannianEDist_of_differential_bound (thinSlabEuclideanSmooth d)
    (fun z v => (euclideanImmersionMetric_norm (coordinateToEuclidean ∘ Y)
      (thinSlabEuclideanSmooth d) (thinSlabEuclideanImmersion d) z v).symm.le) p q

theorem dist_le_of_thinSlabIntrinsicEDist_le {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀) {p q : M} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (h : thinSlabIntrinsicEDist d p q ≤ ENNReal.ofReal ρ) :
    dist (coordinateToEuclidean (Y p)) (coordinateToEuclidean (Y q)) ≤ ρ := by
  have h1 := (edist_le_thinSlabIntrinsicEDist d p q).trans h
  rw [edist_dist] at h1
  exact (ENNReal.ofReal_le_ofReal_iff hρ).mp h1

theorem thinSlabIntrinsicClosedBall_isClosed {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀) (z : M) (ρ : ℝ) :
    IsClosed (thinSlabIntrinsicClosedBall d z ρ) := by
  let instEM : EMetricSpace M := thinSlabIntrinsicEMetric d
  have heq : thinSlabIntrinsicClosedBall d z ρ = Metric.closedEBall z (ENNReal.ofReal ρ) := by
    ext q
    simp only [thinSlabIntrinsicClosedBall, Set.mem_ofPred_eq, Metric.mem_closedEBall,
      thinSlabIntrinsicEDist, edist_comm]
  rw [heq]
  exact Metric.isClosed_closedEBall

/-- Any point with intrinsic distance `< L` from `z` is joined to `z` by a continuous path
staying strictly inside the extrinsic ball `ball (X z) L`. -/
theorem thinSlabIntrinsicEDist_path_in_extrinsic_ball {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀) {z q : M} {L : ℝ} (hL : 0 < L)
    (hlt : thinSlabIntrinsicEDist d z q < ENNReal.ofReal L) :
    ∃ γ : Path z q, ∀ τ : unitInterval,
      dist (coordinateToEuclidean (Y (γ τ))) (coordinateToEuclidean (Y z)) < L := by
  let instT3 : T3Space M := d.closedEmbedding.isEmbedding.t3Space
  let instRB : RiemannianBundle (TangentSpace 𝓘(ℝ,ℂ) : M → Type _) :=
    ⟨(euclideanImmersionMetric (coordinateToEuclidean ∘ Y)
      (thinSlabEuclideanSmooth d) (thinSlabEuclideanImmersion d)).toRiemannianMetric⟩
  have hlt_r : riemannianEDist 𝓘(ℝ,ℂ) z q < ENNReal.ofReal L := hlt
  obtain ⟨γ, hγ0, hγ1, hγ, hlen, -, -⟩ :=
    exists_lt_locally_constant_of_riemannianEDist_lt hlt_r (a := (0 : ℝ)) (b := 1) zero_lt_one
  let pγ : Path z q :=
    { toFun := fun τ => γ τ.1
      continuous_toFun := hγ.continuous.comp continuous_subtype_val
      source' := hγ0
      target' := hγ1 }
  refine ⟨pγ, fun τ => ?_⟩
  have hle_seg : riemannianEDist 𝓘(ℝ,ℂ) z (γ τ.1) ≤ pathELength 𝓘(ℝ,ℂ) γ 0 τ.1 :=
    riemannianEDist_le_pathELength hγ.contMDiffOn hγ0 rfl τ.2.1
  have hseg_le : pathELength 𝓘(ℝ,ℂ) γ 0 τ.1 ≤ pathELength 𝓘(ℝ,ℂ) γ 0 1 := by
    rw [pathELength_eq_lintegral_mfderiv_Icc, pathELength_eq_lintegral_mfderiv_Icc]
    exact MeasureTheory.lintegral_mono_set (Icc_subset_Icc_right τ.2.2)
  have hlt_τ : riemannianEDist 𝓘(ℝ,ℂ) z (γ τ.1) < ENNReal.ofReal L :=
    (hle_seg.trans hseg_le).trans_lt hlen
  have hed : edist (coordinateToEuclidean (Y (γ τ.1))) (coordinateToEuclidean (Y z)) <
      ENNReal.ofReal L := by
    rw [edist_comm]
    exact (edist_le_riemannianEDist_of_differential_bound (thinSlabEuclideanSmooth d)
      (fun u v => (euclideanImmersionMetric_norm (coordinateToEuclidean ∘ Y)
        (thinSlabEuclideanSmooth d) (thinSlabEuclideanImmersion d) u v).symm.le) z (γ τ.1)).trans_lt hlt_τ
  rw [edist_dist] at hed
  exact (ENNReal.ofReal_lt_ofReal_iff hL).mp hed

/-- Any closed intrinsic ball `ℬ̄_ρ(z)` with `z ∈ V` and `dist (X z) 0 + ρ < 2 * r` lies inside `V`
and is compact. -/
theorem thinSlabIntrinsicClosedBall_subset_V_and_compact {M : Type} [TopologicalSpace M]
    [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ} {V : Set M}
    {r β₀ : ℝ} (d : ThinSlabVerticalDisk M Y V r β₀) {z : M} (hz : z ∈ V) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hinside : dist (coordinateToEuclidean (Y z)) 0 + ρ < 2 * r) :
    thinSlabIntrinsicClosedBall d z ρ ⊆ V ∧ IsCompact (thinSlabIntrinsicClosedBall d z ρ) := by
  have hsub : thinSlabIntrinsicClosedBall d z ρ ⊆ V := by
    intro q hq
    set L : ℝ := (ρ + (2 * r - dist (coordinateToEuclidean (Y z)) 0)) / 2 with hL_def
    have hρL : ρ < L := by rw [hL_def]; linarith only [hinside]
    have hLpos : 0 < L := lt_of_le_of_lt hρ hρL
    have hL2r : dist (coordinateToEuclidean (Y z)) 0 + L < 2 * r := by rw [hL_def]; linarith only [hinside]
    have hlt : thinSlabIntrinsicEDist d z q < ENNReal.ofReal L :=
      hq.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hLpos).mpr hρL)
    obtain ⟨γ, hγ⟩ := thinSlabIntrinsicEDist_path_in_extrinsic_ball d hLpos hlt
    have hno_fr : ∀ τ : unitInterval, γ τ ∉ frontier V := by
      intro τ hfr
      have hsph : dist (coordinateToEuclidean (Y (γ τ))) 0 = 2 * r :=
        mem_sphere.mp (d.frontierOnSphere _ hfr)
      have htri := dist_triangle (coordinateToEuclidean (Y (γ τ))) (coordinateToEuclidean (Y z)) 0
      linarith [hγ τ]
    have hclopen : IsClopen {τ : unitInterval | γ τ ∈ V} := by
      refine ⟨?_, d.openV.preimage γ.continuous⟩
      have heq : {τ : unitInterval | γ τ ∈ V} = {τ : unitInterval | γ τ ∈ closure V} := by
        ext τ; constructor
        · exact fun h => subset_closure h
        · intro hcl
          by_contra hnot
          exact hno_fr τ ⟨hcl, by rw [d.openV.interior_eq]; exact hnot⟩
      rw [heq]
      exact isClosed_closure.preimage γ.continuous
    have h0 : (0 : unitInterval) ∈ {τ : unitInterval | γ τ ∈ V} := by simp [γ.source, hz]
    have hall : {τ : unitInterval | γ τ ∈ V} = univ := hclopen.eq_univ ⟨0, h0⟩
    have h1 : (1 : unitInterval) ∈ {τ : unitInterval | γ τ ∈ V} := by rw [hall]; trivial
    simpa [γ.target] using h1
  refine ⟨hsub, ?_⟩
  exact d.isCompact_closure.of_isClosed_subset (thinSlabIntrinsicClosedBall_isClosed d z ρ)
    (hsub.trans subset_closure)

/-- Points at intrinsic distance `< L` from `z ∈ V` (with `dist (X z) 0 + L < 2 * r`) lie in
the extrinsic ball component `Σ_{z, L}`. -/
theorem mem_extrinsicBallComponent_of_intrinsicEDist_lt {M : Type} [TopologicalSpace M]
    [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ} {V : Set M}
    {r β₀ : ℝ} (d : ThinSlabVerticalDisk M Y V r β₀) {z q : M} (hz : z ∈ V) {L : ℝ} (hL : 0 < L)
    (hinside : dist (coordinateToEuclidean (Y z)) 0 + L < 2 * r)
    (hlt : thinSlabIntrinsicEDist d z q < ENNReal.ofReal L) :
    q ∈ thinSlabExtrinsicBallComponent Y V z L := by
  obtain ⟨γ, hγ⟩ := thinSlabIntrinsicEDist_path_in_extrinsic_ball d hL hlt
  have hsub : range γ ⊆ V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (coordinateToEuclidean (Y z)) L := by
    rintro _ ⟨τ, rfl⟩
    have hno_fr : ∀ s : unitInterval, γ s ∉ frontier V := by
      intro s hfr
      have hsph : dist (coordinateToEuclidean (Y (γ s))) 0 = 2 * r :=
        mem_sphere.mp (d.frontierOnSphere _ hfr)
      have htri := dist_triangle (coordinateToEuclidean (Y (γ s))) (coordinateToEuclidean (Y z)) 0
      linarith [hγ s]
    have hclopen : IsClopen {s : unitInterval | γ s ∈ V} := by
      refine ⟨?_, d.openV.preimage γ.continuous⟩
      have heq : {s : unitInterval | γ s ∈ V} = {s : unitInterval | γ s ∈ closure V} := by
        ext s; constructor
        · exact fun h => subset_closure h
        · intro hcl; by_contra hnot; exact hno_fr s ⟨hcl, by rw [d.openV.interior_eq]; exact hnot⟩
      rw [heq]; exact isClosed_closure.preimage γ.continuous
    have hall : {s : unitInterval | γ s ∈ V} = univ := hclopen.eq_univ ⟨0, by simp [γ.source, hz]⟩
    have hmemV : γ τ ∈ V := by
      have hτ : τ ∈ {s : unitInterval | γ s ∈ V} := by rw [hall]; trivial
      exact hτ
    exact ⟨hmemV, mem_ball.mpr (hγ τ)⟩
  have hconn : IsPreconnected (range γ) := isPreconnected_range γ.continuous
  have hz_mem : z ∈ range γ := ⟨0, γ.source⟩
  have hq_mem : q ∈ range γ := ⟨1, γ.target⟩
  exact hconn.subset_connectedComponentIn hz_mem hsub hq_mem

/-- **Intrinsic linear point selection on `ThinSlabVerticalDisk` (CM IV Lemma II.2.3).**
Works without `[PreconnectedSpace M]` by maximizing `(2 * R - d_Σ(z, x)) * f x` directly on the
compact closed intrinsic ball `ℬ̄_{2 R}(z)`, giving `ℬ̄_ρ(p) ⊆ ℬ_{2 R}(z)` on ALL of `M`. -/
theorem thin_slab_intrinsic_point_selection {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀) {z : M} (hz : z ∈ V) {R : ℝ} (hR : 0 < R)
    (hinside : dist (coordinateToEuclidean (Y z)) 0 + 2 * R < 2 * r)
    {f : M → ℝ} (hf_cont : Continuous f) (hf_pos : 0 < f z) :
    ∃ (p : M) (ρ : ℝ),
      p ∈ V ∧ 0 < ρ ∧ ρ ≤ R ∧
      thinSlabIntrinsicClosedBall d p ρ ⊆ thinSlabIntrinsicOpenBall d z (2 * R) ∧
      R * f z ≤ ρ * f p ∧ 0 < f p ∧
      ∀ q ∈ thinSlabIntrinsicClosedBall d p ρ, f q ≤ 2 * f p := by
  let instEM : EMetricSpace M := thinSlabIntrinsicEMetric d
  set B : Set M := thinSlabIntrinsicClosedBall d z (2 * R)
  have ⟨hB_subV, hB_comp⟩ :=
    thinSlabIntrinsicClosedBall_subset_V_and_compact d hz (by positivity) hinside
  have hB_fin (x : M) (hx : x ∈ B) : thinSlabIntrinsicEDist d z x ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hx
  have hdz_cont : ContinuousOn (fun x : M => (thinSlabIntrinsicEDist d z x).toReal) B := by
    have hfinB : ∀ a b : B, edist a b ≠ ⊤ := fun a b => by
      change thinSlabIntrinsicEDist d a.1 b.1 ≠ ⊤
      have h1 : thinSlabIntrinsicEDist d a.1 b.1 ≤
          thinSlabIntrinsicEDist d z a.1 + thinSlabIntrinsicEDist d z b.1 := by
        rw [thinSlabIntrinsicEDist_comm d z a.1]
        exact thinSlabIntrinsicEDist_triangle d a.1 z b.1
      exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hB_fin a.1 a.2, hB_fin b.1 b.2⟩) h1
    let instMetricB : MetricSpace B := EMetricSpace.toMetricSpace hfinB
    let z' : B := ⟨z, by show thinSlabIntrinsicEDist d z z ≤ _; rw [thinSlabIntrinsicEDist_self]; exact zero_le⟩
    have hc : Continuous (fun x : B => dist x z') := continuous_id.dist continuous_const
    rw [continuousOn_iff_continuous_domRestrict]
    refine hc.congr (fun x => ?_)
    change (thinSlabIntrinsicEDist d x.1 z).toReal = (thinSlabIntrinsicEDist d z x.1).toReal
    rw [thinSlabIntrinsicEDist_comm]
  let w : M → ℝ := fun x => (2 * R - (thinSlabIntrinsicEDist d z x).toReal) * f x
  have hw_cont : ContinuousOn w B :=
    (continuousOn_const.sub hdz_cont).mul hf_cont.continuousOn
  have hz_mem : z ∈ B := by
    show thinSlabIntrinsicEDist d z z ≤ ENNReal.ofReal (2 * R)
    rw [thinSlabIntrinsicEDist_self]; exact zero_le
  obtain ⟨p, hpB, hmax⟩ := hB_comp.exists_isMaxOn ⟨z, hz_mem⟩ hw_cont
  have hdp_le : (thinSlabIntrinsicEDist d z p).toReal ≤ 2 * R :=
    ENNReal.toReal_le_of_le_ofReal (by linarith) hpB
  have hinit : 2 * R * f z ≤ (2 * R - (thinSlabIntrinsicEDist d z p).toReal) * f p := by
    have h : w z ≤ w p := hmax hz_mem
    simpa only [w, thinSlabIntrinsicEDist_self, ENNReal.toReal_zero, sub_zero] using h
  have hwpos : 0 < (2 * R - (thinSlabIntrinsicEDist d z p).toReal) * f p :=
    (mul_pos (by linarith) hf_pos).trans_le hinit
  have hfp_pos : 0 < f p := by
    by_contra hnot
    exact (not_le_of_gt hwpos) (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hdp_le) (le_of_not_gt hnot))
  have hslack : 0 < 2 * R - (thinSlabIntrinsicEDist d z p).toReal :=
    (mul_pos_iff_of_pos_right hfp_pos).mp hwpos
  set ρ : ℝ := (2 * R - (thinSlabIntrinsicEDist d z p).toReal) / 2
  have hρ_pos : 0 < ρ := div_pos hslack (by norm_num)
  have hρ_le : ρ ≤ R := by dsimp [ρ]; linarith [ENNReal.toReal_nonneg (a := thinSlabIntrinsicEDist d z p)]
  have h2ρ : 2 * ρ = 2 * R - (thinSlabIntrinsicEDist d z p).toReal := by dsimp [ρ]; ring
  have hsub_open : thinSlabIntrinsicClosedBall d p ρ ⊆ thinSlabIntrinsicOpenBall d z (2 * R) := by
    intro q hq
    have htri := thinSlabIntrinsicEDist_triangle d z p q
    have hzp : thinSlabIntrinsicEDist d z p = ENNReal.ofReal (thinSlabIntrinsicEDist d z p).toReal :=
      (ENNReal.ofReal_toReal (hB_fin p hpB)).symm
    have hsum : thinSlabIntrinsicEDist d z q ≤
        ENNReal.ofReal ((thinSlabIntrinsicEDist d z p).toReal + ρ) := by
      rw [ENNReal.ofReal_add ENNReal.toReal_nonneg hρ_pos.le, ← hzp]
      exact htri.trans (add_le_add le_rfl hq)
    exact hsum.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))
  refine ⟨p, ρ, hB_subV hpB, hρ_pos, hρ_le, hsub_open, by nlinarith [hinit, h2ρ], hfp_pos, ?_⟩
  intro q hq
  have hqB : q ∈ B := le_of_lt (show thinSlabIntrinsicEDist d z q < ENNReal.ofReal (2 * R) from hsub_open hq)
  by_cases hfq : 0 ≤ f q
  · have hdq_le : (thinSlabIntrinsicEDist d z q).toReal ≤ (thinSlabIntrinsicEDist d z p).toReal + ρ := by
      have htri := thinSlabIntrinsicEDist_triangle d z p q
      have hzp : thinSlabIntrinsicEDist d z p = ENNReal.ofReal (thinSlabIntrinsicEDist d z p).toReal :=
        (ENNReal.ofReal_toReal (hB_fin p hpB)).symm
      have hsum : thinSlabIntrinsicEDist d z q ≤
          ENNReal.ofReal ((thinSlabIntrinsicEDist d z p).toReal + ρ) := by
        rw [ENNReal.ofReal_add ENNReal.toReal_nonneg hρ_pos.le, ← hzp]
        exact htri.trans (add_le_add le_rfl hq)
      exact ENNReal.toReal_le_of_le_ofReal (by linarith [ENNReal.toReal_nonneg (a := thinSlabIntrinsicEDist d z p)]) hsum
    have hgap : ρ ≤ 2 * R - (thinSlabIntrinsicEDist d z q).toReal := by linarith
    have hlow := mul_le_mul_of_nonneg_right hgap hfq
    have hup : w q ≤ w p := hmax hqB
    have hcmp : ρ * f q ≤ ρ * (2 * f p) := by dsimp [w] at hup; nlinarith [hlow, hup, h2ρ]
    exact (mul_le_mul_iff_right₀ hρ_pos).mp hcmp
  · exact (le_of_lt (lt_of_not_ge hfq)).trans (by linarith)

/-! ## Statement-first interfaces for Nodes D1/D2/D3, D4/D5, and E0 -/

/-- **CM IV `(III.1.1')` intrinsic blow-up pair** on a thin-slab disk with arbitrary fixed
intrinsic radius factor `R₁` (`R₁ ≥ 8` for Direct T5 Bypass; `R₁ = 8` is original `(III.1.1)`). -/
structure ThinSlabPairIII11 {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀) (C₁ R₁ : ℝ) (y : M) (s : ℝ) : Prop where
  memV : y ∈ V
  s_pos : 0 < s
  scale_eq : surfaceCurvatureScale Y y = C₁ / s
  intrinsic_controlled : ∀ q : M, thinSlabIntrinsicEDist d y q ≤ ENNReal.ofReal (R₁ * s) →
    surfaceCurvatureScale Y q ≤ 2 * surfaceCurvatureScale Y y

/-- Monotonicity of `ThinSlabPairIII11` in the intrinsic radius factor `R₁`. -/
theorem ThinSlabPairIII11.mono {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ C₁ R₁ R₁' : ℝ}
    {d : ThinSlabVerticalDisk M Y V r β₀} {y : M} {s : ℝ}
    (pair : ThinSlabPairIII11 d C₁ R₁ y s) (hR : R₁' ≤ R₁) :
    ThinSlabPairIII11 d C₁ R₁' y s where
  memV := pair.memV
  s_pos := pair.s_pos
  scale_eq := pair.scale_eq
  intrinsic_controlled q hq :=
    pair.intrinsic_controlled q (hq.trans (ENNReal.ofReal_le_ofReal (by nlinarith [pair.s_pos])))

/-- Every extrinsic `ThinSlabBlowupPair` with `0 ≤ R₁ ≤ C` and `dist (X y) 0 + R₁ * s < 2 * r` is a
`ThinSlabPairIII11`. -/
theorem ThinSlabBlowupPair.toPairIII11 {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ C C₁ R₁ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀) {y : M} {s : ℝ}
    (pair : ThinSlabBlowupPair Y V C C₁ y s) (hR₁0 : 0 ≤ R₁) (hRC : R₁ ≤ C)
    (hinside : dist (coordinateToEuclidean (Y y)) 0 + R₁ * s < 2 * r) :
    ThinSlabPairIII11 d C₁ R₁ y s where
  memV := pair.memV
  s_pos := pair.s_pos
  scale_eq := pair.scale_eq
  intrinsic_controlled q hq := by
    have hqV : q ∈ V :=
      (thinSlabIntrinsicClosedBall_subset_V_and_compact d pair.memV
        (mul_nonneg hR₁0 pair.s_pos.le) hinside).1 hq
    have hdist : dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) ≤ R₁ * s := by
      rw [dist_comm]
      exact dist_le_of_thinSlabIntrinsicEDist_le d (mul_nonneg hR₁0 pair.s_pos.le) hq
    exact pair.controlled q hqV (hdist.trans (by nlinarith [pair.s_pos]))

/-- **CM IV Theorem II.2.2 output (`ThinSlabPairGraph`, Nodes D1 + D2/D3)** for a `(III.1.1)`
pair `(y, s)` inside `Σ_{y, R_loc}`. -/
structure ThinSlabPairGraph {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀)
    (y : M) (s R_loc : ℝ) (N : ℕ) (ε C₂ C₃ : ℝ) where
  T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)
  Ψ : ℂ → M
  u : ℂ → ℝ
  α : ℝ
  mg : AlmostFlatMultigraph (fun q => Y q - Y y) (surfaceCurvatureScale Y) T Ψ u
    (s / 4) (R_loc / (2 * C₂)) α N ε
  mapsTo_comp : ∀ w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) α N,
    Ψ w ∈ thinSlabExtrinsicBallComponent Y V y R_loc
  injOn : InjOn Ψ (almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) α N)
  sep_inner : ∀ w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) α N,
    w + logarithmicGraphStep ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) α N →
    w.re = Real.log s → C₃ * s ≤ |sublinearSepSeparation u w|
  near_center : ∃ θ₀ : ℝ, α < θ₀ ∧ θ₀ < α + 2 * Real.pi * (N : ℝ) ∧
    thinSlabIntrinsicEDist d y (Ψ ((Real.log s : ℂ) + (θ₀ : ℂ) * I)) ≤ ENNReal.ofReal (2 * s)

/-- **Nodes D1 + D2/D3 interface (CM IV Theorem II.2.2)**:
for any `N ≥ 3`, `0 < ε ≤ 1 / 1000`, and `C₂_min ≥ 8`, there exist `C₁ ≥ 1`, `C₂ ≥ C₂_min`,
`C₃ > 0` such that every `(III.1.1)` pair `(y, s)` inside `B_{R_loc}(y) ⊂ B_{2 r}(0)` with
`4 C₂ s < R_loc` admits a `ThinSlabPairGraph`. -/
def ThinSlabThmII22Data : Prop :=
  ∀ (N : ℕ) (ε C₂_min : ℝ), 3 ≤ N → 0 < ε → ε ≤ 1 / 1000 → 8 ≤ C₂_min →
    ∃ (C₁ C₂ C₃ : ℝ), 1 ≤ C₁ ∧ C₂_min ≤ C₂ ∧ 0 < C₃ ∧
      ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
        [IsManifold 𝓘(ℝ,ℂ) ∞ M] (Y : M → Fin 3 → ℝ) (V : Set M) (r β₀ : ℝ)
        (d : ThinSlabVerticalDisk M Y V r β₀) (y : M) (s R_loc : ℝ),
        ThinSlabPairIII11 d C₁ 8 y s →
        0 < R_loc → dist (coordinateToEuclidean (Y y)) 0 + R_loc < 2 * r →
        4 * C₂ * s < R_loc →
        Nonempty (ThinSlabPairGraph d y s R_loc N ε C₂ C₃)

/-- **CM IV Proposition II.1.3 output (`ThinSlabOtherHalfData`, Nodes D4 + D5)**:
for a pair `(y, s)` and its `ThinSlabPairGraph`, gives the regions `E ⊆ Ê` between the sheets
and the lower half `Σ₋`, with `Ê ∩ Σ` covered by the `N`-turn graph `g` and the `(N - 2)`-turn
other half `Σ̂₂`, separation `z ∈ Σ₋ \ Ê → ℬ̄_{|z|/2}(z) ⊆ Σ₋`, and ordering below `g` outside
`B_{4 s}(y)`. -/
structure ThinSlabOtherHalfData {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀)
    {y : M} {s R_loc : ℝ} {N : ℕ} {ε C₂ C₃ : ℝ}
    (g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃) where
  E : Set M
  Ehat : Set M
  SigmaMinus : Set M
  open_E : IsOpen E
  open_Ehat : IsOpen Ehat
  open_SigmaMinus : IsOpen SigmaMinus
  E_sub_Ehat : E ⊆ Ehat
  SigmaMinus_sub_comp : SigmaMinus ⊆ thinSlabExtrinsicBallComponent Y V y (R_loc / (4 * C₂))
  disjoint_E_SigmaMinus : Disjoint E SigmaMinus
  graph_sub_E : ∀ w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (g.α + 2 * Real.pi) (N - 2),
    g.Ψ w ∈ E
  graph_sub_Ehat : ∀ w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N, g.Ψ w ∈ Ehat
  other_half_graph :
    ∃ (T₂ : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) (Ψ₂ : ℂ → M) (u₂ : ℂ → ℝ) (α₂ : ℝ),
      AlmostFlatMultigraph (fun q => Y q - Y y) (surfaceCurvatureScale Y) T₂ Ψ₂ u₂
        (3 * s / 4) (R_loc / (4 * C₂)) α₂ (N - 2) (1 / 1000) ∧
      (∀ w ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) α₂ (N - 2),
        |u₂ w| ≤ 4 * Real.exp w.re) ∧
      ∀ q ∈ Ehat,
        2 * s < dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) →
        dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) < R_loc / (5 * C₂) →
        (∃ w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N, g.Ψ w = q) ∨
        (∃ w ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) α₂ (N - 2), Ψ₂ w = q)
  intrinsic_ball_in_SigmaMinus :
    ∀ q ∈ SigmaMinus, q ∉ Ehat →
      4 * s < dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) →
      dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) * 3 / 2 < R_loc / (5 * C₂) →
      thinSlabIntrinsicClosedBall d q
        (dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) / 2) ⊆ SigmaMinus
  frontier_sub :
    ∀ q ∈ frontier SigmaMinus,
      dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) < R_loc / (5 * C₂) →
      q ∈ Ehat ∨ dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) ≤ 4 * s
  below_graph :
    Real.sqrt ((g.T ![0, 0, 1] 0) ^ 2 + (g.T ![0, 0, 1] 1) ^ 2) ≤ 1 / 100 →
    ∀ q ∈ SigmaMinus, 4 * s < dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) →
      ∀ w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (g.α + 4 * Real.pi) (N - 4),
        spatialGraphProjection 0 1 (Y q) = spatialGraphProjection 0 1 (Y (g.Ψ w)) →
        Y q 2 < Y (g.Ψ w) 2
  -- Concrete second `(N - 2)`-turn multivalued graph `Σ̂₂` (other half of `E` / `Ê`) in the same frame `g.T`
  Ψ₂ : ℂ → M
  u₂ : ℂ → ℝ
  α₂ : ℝ
  mg₂ : AlmostFlatMultigraph (fun q => Y q - Y y) (surfaceCurvatureScale Y) g.T Ψ₂ u₂
    (3 * s / 4) (R_loc / (4 * C₂)) α₂ (N - 2) (1 / 1000)
  mapsTo_comp₂ : ∀ w ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) α₂ (N - 2),
    Ψ₂ w ∈ thinSlabExtrinsicBallComponent Y V y R_loc
  injOn₂ : InjOn Ψ₂ (almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) α₂ (N - 2))
  height₂ : ∀ w ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) α₂ (N - 2),
    |u₂ w| ≤ 4 * Real.exp w.re
  disjoint_graphs : Disjoint
    (g.Ψ '' almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N)
    (Ψ₂ '' almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) α₂ (N - 2))
  graph₂_sub_E : ∀ w ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) (α₂ + 2 * Real.pi) (N - 4),
    Ψ₂ w ∈ E
  graph₂_sub_Ehat : ∀ w ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) α₂ (N - 2), Ψ₂ w ∈ Ehat
  near_center₂ : ∃ θ₂ : ℝ, α₂ < θ₂ ∧ θ₂ < α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) ∧
    Ψ₂ ((Real.log s : ℂ) + (θ₂ : ℂ) * I) ∈ thinSlabExtrinsicBallComponent Y V y (4 * s)
  interleaved : ∀ w₂ ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) α₂ (N - 2),
    ∃ w_lo ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N,
    ∃ w_hi ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N,
      Complex.exp w_lo = Complex.exp w₂ ∧ Complex.exp w_hi = Complex.exp w₂ ∧
      g.u w_lo < u₂ w₂ ∧ u₂ w₂ < g.u w_hi
  interleaved_inner : ∀ w₂ ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) (α₂ + 4 * Real.pi) (N - 6),
    ∃ w_lo ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (g.α + 2 * Real.pi) (N - 2),
    ∃ w_hi ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (g.α + 2 * Real.pi) (N - 2),
      Complex.exp w_lo = Complex.exp w₂ ∧ Complex.exp w_hi = Complex.exp w₂ ∧
      g.u w_lo < u₂ w₂ ∧ u₂ w₂ < g.u w_hi
  -- Core/annulus characterization of `Ê` and strengthened frontier of `Σ₋`
  Ehat_inner_sub_comp : ∀ q ∈ Ehat,
    dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) < 8 * s →
    q ∈ thinSlabExtrinsicBallComponent Y V y (8 * s)
  Ehat_annulus_sub_graphs : ∀ q ∈ Ehat,
    2 * s < dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) →
    dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) < R_loc / (5 * C₂) →
    q ∈ g.Ψ '' almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N ∨
    q ∈ Ψ₂ '' almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) α₂ (N - 2)
  frontier_sub_core : ∀ q ∈ frontier SigmaMinus,
    dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) < R_loc / (5 * C₂) →
    q ∈ closure (g.Ψ '' almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (g.α + 2 * Real.pi) (N - 2) ∪
      Ψ₂ '' almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) (α₂ + 2 * Real.pi) (N - 4)) ∨
    q ∈ closure (thinSlabExtrinsicBallComponent Y V y (4 * s))
  -- Bottom-seam contact of `Σ₋` along both `g.Ψ` and `Ψ₂`
  bottom_seam_in_SigmaMinus :
    ∀ ρ : ℝ, 4 * s < ρ → ρ < R_loc / (5 * C₂) → ∀ η : ℝ, 0 < η →
      (∃ w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N,
        w.re = Real.log ρ ∧
        ((∀ z ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N,
            z + logarithmicGraphStep ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N →
            0 < g.T ![0, 0, 1] 2 * sublinearSepSeparation g.u z → |w.im - g.α| < η) ∧
         (∀ z ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N,
            z + logarithmicGraphStep ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N →
            g.T ![0, 0, 1] 2 * sublinearSepSeparation g.u z < 0 →
              |w.im - (g.α + 2 * Real.pi * (N : ℝ))| < η) ∧
         (|w.im - g.α| < η ∨ |w.im - (g.α + 2 * Real.pi * (N : ℝ))| < η)) ∧
        ∃ q ∈ SigmaMinus \ closure (g.Ψ '' almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N ∪
            Ψ₂ '' almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) α₂ (N - 2)),
          thinSlabIntrinsicEDist d (g.Ψ w) q < ENNReal.ofReal η) ∧
      (∃ w ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) α₂ (N - 2),
        w.re = Real.log ρ ∧
        ((∀ z ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) α₂ (N - 2),
            z + logarithmicGraphStep ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) α₂ (N - 2) →
            0 < g.T ![0, 0, 1] 2 * sublinearSepSeparation u₂ z → |w.im - α₂| < η) ∧
         (∀ z ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) α₂ (N - 2),
            z + logarithmicGraphStep ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) α₂ (N - 2) →
            g.T ![0, 0, 1] 2 * sublinearSepSeparation u₂ z < 0 →
              |w.im - (α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ))| < η) ∧
         (|w.im - α₂| < η ∨ |w.im - (α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ))| < η)) ∧
        ∃ q ∈ SigmaMinus \ closure (g.Ψ '' almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N ∪
            Ψ₂ '' almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) α₂ (N - 2)),
          thinSlabIntrinsicEDist d (Ψ₂ w) q < ENNReal.ofReal η)

/-- **Nodes D4 + D5 interface (CM IV Proposition II.1.3)** with universal `ε₀ > 0`, `C₂_min ≥ 8`,
slab-thickness tolerance `β_II13 > 0`, and full nesting of lower halves across stacked pairs. -/
def ThinSlabPropII13Data : Prop :=
  ∃ (ε₀ C₂_min : ℝ), 0 < ε₀ ∧ 8 ≤ C₂_min ∧
    ∀ (N : ℕ) (ε C₁ C₂ C₃ : ℝ), 3 ≤ N → 0 < ε → ε ≤ 1 / 1000 → ε ≤ ε₀ →
      2 * utsGrowthSheets + 24 ≤ (N : ℝ) →
      ε ^ 2 * utsMgTinyConstant ≤ 1 / 2 →
      2 * Real.pi * (N : ℝ) * ε ≤ 1 / 100 →
      1 ≤ C₁ → C₂_min ≤ C₂ → 0 < C₃ →
      ∃ (C₀ β_II13 : ℝ), 1 ≤ C₀ ∧ 0 < β_II13 ∧
        ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
          [IsManifold 𝓘(ℝ,ℂ) ∞ M] (Y : M → Fin 3 → ℝ) (V : Set M) (r β₀ : ℝ)
          (d : ThinSlabVerticalDisk M Y V r β₀),
          ∃ oh_of : ∀ {y : M} {s R_loc : ℝ},
            ThinSlabPairIII11 d C₁ 8 y s →
            0 < R_loc → dist (coordinateToEuclidean (Y y)) 0 + R_loc < 2 * r →
            8 * C₂ * C₀ * s < R_loc →
            β₀ * r ≤ β_II13 * R_loc →
            (g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃) →
            ThinSlabOtherHalfData d g,
          ∀ {y : M} {s R_loc : ℝ}
            (hp : ThinSlabPairIII11 d C₁ 8 y s)
            (hR : 0 < R_loc) (hB : dist (coordinateToEuclidean (Y y)) 0 + R_loc < 2 * r)
            (hscale : 8 * C₂ * C₀ * s < R_loc) (hβ : β₀ * r ≤ β_II13 * R_loc)
            (g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃)
            {y' : M} {s' R_loc' : ℝ}
            (hp' : ThinSlabPairIII11 d C₁ 8 y' s')
            (hR' : 0 < R_loc') (hB' : dist (coordinateToEuclidean (Y y')) 0 + R_loc' < 2 * r)
            (hscale' : 8 * C₂ * C₀ * s' < R_loc') (hβ' : β₀ * r ≤ β_II13 * R_loc')
            (g' : ThinSlabPairGraph d y' s' R_loc' N ε C₂ C₃),
            R_loc' + 4 * C₂ * (dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) + s) ≤ R_loc →
            y' ∈ (oh_of hp hR hB hscale hβ g).SigmaMinus →
            thinSlabExtrinsicBallComponent Y V y' (4 * s') ⊆
              (oh_of hp hR hB hscale hβ g).SigmaMinus \
                ((oh_of hp hR hB hscale hβ g).E ∪ thinSlabExtrinsicBallComponent Y V y (4 * s)) →
            ((4 * s < dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) ∧
              32 * s' ≤ dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y))) ∨
             (y' ∉ thinSlabExtrinsicBallComponent Y V y (8 * s) ∧ 32 * s' ≤ s)) →
            (oh_of hp' hR' hB' hscale' hβ' g').SigmaMinus ⊆
              (oh_of hp hR hB hscale hβ g).SigmaMinus ∪ thinSlabExtrinsicBallComponent Y V y (4 * s)

/-- **Node E0 interface (`(P★)` / CM IV Proposition I.0.11, Direct T5 Bypass form)**:
fixes a uniform intrinsic radius factor `R₁ ≥ 8` depending only on `(N, ε, C₁, C₂, C₃)`,
and for every curvature threshold `C_target > 0`, produces a uniform jump factor `C_jump ≥ 32`
finding a high-curvature point `z ∈ oh.SigmaMinus ∩ Σ_{y, C_jump * s / 2}` satisfying either
Alt (1) (`8 * s < |z - y|` and `C_target ≤ |z - y| * κ(z)`) or Alt (2)
(`|z - y| ≤ 8 * s`, `z ∉ Σ_{y, 8 * s}`, `ℬ̄_{2 s}(z) ⊆ Σ₋ \ (E ∪ Σ_{y, 4 s})`,
and `C_target ≤ 8 * s * κ(z)`). -/
def ThinSlabPStarData : Prop :=
  ∀ (N : ℕ) (ε C₁ C₂ C₃ : ℝ),
    3 ≤ N → 0 < ε → ε ≤ 1 / 1000 →
    2 * utsGrowthSheets + 24 ≤ (N : ℝ) →
    ε ^ 2 * utsMgTinyConstant ≤ 1 / 2 →
    2 * Real.pi * (N : ℝ) * ε ≤ 1 / 100 →
    1 ≤ C₁ → 8 ≤ C₂ → 0 < C₃ →
    ∃ R₁ : ℝ, 8 ≤ R₁ ∧
      ∀ (C_target : ℝ), 0 < C_target →
        ∃ C_jump : ℝ, 32 ≤ C_jump ∧
          ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
            [IsManifold 𝓘(ℝ,ℂ) ∞ M] (Y : M → Fin 3 → ℝ) (V : Set M) (r β₀ : ℝ)
            (d : ThinSlabVerticalDisk M Y V r β₀) (y : M) (s R_loc : ℝ),
            ThinSlabPairIII11 d C₁ R₁ y s →
            0 < R_loc → dist (coordinateToEuclidean (Y y)) 0 + R_loc < 2 * r →
            4 * C_jump * C₂ * s < R_loc →
            ∀ (g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃)
              (oh : ThinSlabOtherHalfData d g),
              (∃ z ∈ oh.SigmaMinus,
                z ∈ thinSlabExtrinsicBallComponent Y V y (C_jump * s / 2) ∧
                8 * s < dist (coordinateToEuclidean (Y z)) (coordinateToEuclidean (Y y)) ∧
                C_target ≤ dist (coordinateToEuclidean (Y z)) (coordinateToEuclidean (Y y)) *
                  surfaceCurvatureScale Y z) ∨
              (∃ z ∈ oh.SigmaMinus,
                z ∈ thinSlabExtrinsicBallComponent Y V y (C_jump * s / 2) ∧
                dist (coordinateToEuclidean (Y z)) (coordinateToEuclidean (Y y)) ≤ 8 * s ∧
                z ∉ thinSlabExtrinsicBallComponent Y V y (8 * s) ∧
                thinSlabIntrinsicClosedBall d z (2 * s) ⊆
                  oh.SigmaMinus \ (oh.E ∪ thinSlabExtrinsicBallComponent Y V y (4 * s)) ∧
                C_target ≤ (8 * s) * surfaceCurvatureScale Y z)

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.thin_slab_intrinsic_point_selection
#print axioms TwoAxisHelicoid.ThinSlabBlowupPair.toPairIII11
