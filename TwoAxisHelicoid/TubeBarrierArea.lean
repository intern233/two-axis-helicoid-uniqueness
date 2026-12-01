import TwoAxisHelicoid.TubeStableDisk
import TwoAxisHelicoid.Vendor.Plateau.Geometry.MinimalSurface.Plateau.LocalAreaMinimality

/-!
Osserman step 5: domain-metric area against Euclidean area near the flat
core of a region barrier.

The conformal domain metric is `δ⁻²` times Euclidean
(`canonicalPositiveDomainMetric_inner`), so its area density is `δ⁻²` times
the Euclidean one (two-dimensional Jacobian). Consequences:
* the areas are **equal** on parameter sets mapped into the core `{δ = 1}`;
* on parameter sets mapped where `δ ≥ 1 - t`, the domain area is at most
  `(1-t)⁻²` times the Euclidean area. By the quartic flatness of the barrier,
  `t = Cε⁴` within distance `ε` of the core.

Hence a Euclidean area saving on an interior parameter ball transfers to the
domain metric. If a Lipschitz replacement of an F6 Morrey disk on a ball
(with the same sphere values) saves Euclidean area `S > 2t·A`, where `A` is
the area of the disk on that ball, this contradicts the local area
minimality of Morrey disks, `IsMorreyDisk.area_closedBall_le_of_eqOn_sphere`.
With `t = Cε⁴`, `A ≤ A₀ε²` and `S ≥ c₀ε²`, the condition is
`2 C A₀ ε⁴ < c₀`, which holds for small `ε`.

Reuses `canonicalPositiveDomainMetric_inner` (Conformal/PositiveDomain),
`riemannianAreaDensity`, `riemannianArea`, `tangentTwoJacobian` (Measure/Area),
`IsMorreyDisk.area_closedBall_le_of_eqOn_sphere` (LocalAreaMinimality), and
`IsTubeRegionBarrier.flat`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Function Manifold Bundle MeasureTheory Topology InnerProductSpace Metric
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Topology
open scoped Topology ContDiff Manifold RealInnerProductSpace NNReal ENNReal

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-- The two-dimensional Jacobian scales by `c²` under a conformal factor `c²`. -/
theorem tangentTwoJacobian_conformal_scale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {g g' : SmoothRiemannianMetric I M} {x : M} {c : ℝ}
    (scale : ∀ v w : TangentSpace I x,g'.inner x v w=c^2*g.inner x v w) (v w : TangentSpace I x) :
    tangentTwoJacobian g' v w=c^2*tangentTwoJacobian g v w := by
  unfold tangentTwoJacobian
  rw [scale,scale,scale]
  have e : c^2*g.inner x v v*(c^2*g.inner x w w)-(c^2*g.inner x v w)^2=
      (c^2)^2*(g.inner x v v*g.inner x w w-g.inner x v w^2) := by ring
  rw [e,Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity)]

/-- The area density of the conformal domain metric is `δ⁻²` times the
Euclidean one. -/
theorem canonicalPositiveDomainMetric_areaDensity {δ : 𝔼 → ℝ}
    (hδ : ContMDiff 𝓘(ℝ,𝔼) 𝓘(ℝ,ℝ) ∞ δ) (U : TopologicalSpace.Opens 𝔼) (hU : ∀ x,x∈U ↔ 0< δ x)
    (u : ℂ → U) (z : ℂ) :
    riemannianAreaDensity (canonicalPositiveDomainMetric (euclideanMetric (E := 𝔼)) hδ U hU) u z=
      (δ (u z : 𝔼))⁻¹^2*riemannianAreaDensity ((euclideanMetric (E := 𝔼)).restrictOpen U) u z := by
  unfold riemannianAreaDensity
  exact tangentTwoJacobian_conformal_scale
    (fun v w => canonicalPositiveDomainMetric_inner _ hδ U hU (u z) v w) _ _

/-- On parameters mapped into the core the two areas coincide. -/
theorem canonical_domain_area_core_eq {δ : 𝔼 → ℝ}
    (hδ : ContMDiff 𝓘(ℝ,𝔼) 𝓘(ℝ,ℝ) ∞ δ) (U : TopologicalSpace.Opens 𝔼) (hU : ∀ x,x∈U ↔ 0< δ x)
    {u : ℂ → U} {s : Set ℂ} (hs : MeasurableSet s) (core : ∀ z∈s,δ (u z : 𝔼)=1) :
    riemannianArea (canonicalPositiveDomainMetric (euclideanMetric (E := 𝔼)) hδ U hU) u s=
      riemannianArea ((euclideanMetric (E := 𝔼)).restrictOpen U) u s := by
  unfold riemannianArea
  apply setIntegral_congr_fun hs
  intro z hz
  rw [canonicalPositiveDomainMetric_areaDensity,core z hz]
  simp

/-- On parameters mapped where `δ ≥ 1 - t`, the domain area is at most
`(1-t)⁻²` times the Euclidean area. -/
theorem canonical_domain_area_near_core_le {δ : 𝔼 → ℝ}
    (hδ : ContMDiff 𝓘(ℝ,𝔼) 𝓘(ℝ,ℝ) ∞ δ) (U : TopologicalSpace.Opens 𝔼) (hU : ∀ x,x∈U ↔ 0< δ x)
    {u : ℂ → U} {s : Set ℂ} {t : ℝ} (ht : t<1) (lower : ∀ z∈s,1-t≤ δ (u z : 𝔼))
    (integrable : IntegrableOn (riemannianAreaDensity ((euclideanMetric (E := 𝔼)).restrictOpen U) u) s) :
    riemannianArea (canonicalPositiveDomainMetric (euclideanMetric (E := 𝔼)) hδ U hU) u s≤
      (1-t)⁻¹^2*riemannianArea ((euclideanMetric (E := 𝔼)).restrictOpen U) u s := by
  unfold riemannianArea
  rw [← integral_const_mul]
  refine setIntegral_mono_of_nonneg (fun z _ => riemannianAreaDensity_nonneg _ _ _) (fun z hz => ?_)
    (Integrable.const_mul integrable _)
  rw [canonicalPositiveDomainMetric_areaDensity]
  apply mul_le_mul_of_nonneg_right _ (riemannianAreaDensity_nonneg _ _ _)
  have h1 : 0<1-t := by linarith
  have h2 := lower z hz
  exact pow_le_pow_left₀ (inv_nonneg.mpr (h1.le.trans h2)) (inv_anti₀ h1 h2) 2

/-- Quartic flatness: within `ε ≤ ρ` of the core, `δ ≥ 1 - Cε⁴` with `C ≥ 0`. -/
theorem IsTubeRegionBarrier.near_core_lower {S Ω : Set 𝔼} {x₀ : 𝔼} {R c : ℝ} {δ : 𝔼 → ℝ}
    (h : IsTubeRegionBarrier S Ω x₀ R c δ) :
    ∃ C ρ : ℝ,0≤ C ∧ 0< ρ ∧ ∀ (y : 𝔼) (ε : ℝ),ε≤ ρ → (∃ x,δ x=1 ∧ ‖y-x‖≤ ε) → 1-C*ε^4≤ δ y := by
  obtain ⟨C,ρ,hρ,flat⟩ := h.flat
  refine ⟨max C 0,ρ,le_max_right _ _,hρ,fun y ε hερ ⟨x,hx,hy⟩ => ?_⟩
  have key := flat x hx (y-x) (hy.trans hερ)
  rw [add_sub_cancel] at key
  have hw : ‖y-x‖^4≤ ε^4 := pow_le_pow_left₀ (norm_nonneg _) hy 4
  have h1 : C*‖y-x‖^4≤ max C 0*‖y-x‖^4 :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have h2 : max C 0*‖y-x‖^4≤ max C 0*ε^4 := mul_le_mul_of_nonneg_left hw (le_max_right _ _)
  linarith

/-- **Osserman step 5.** A Lipschitz replacement of an F6 Morrey disk on an
interior parameter ball, with the same sphere values and mapped where
`δ ≥ 1 - t`, cannot save more than `2t` times the (core, Euclidean) area of
the disk on that ball. -/
theorem barrier_metric_saving_contradiction {S Ω : Set 𝔼} {x₀ : 𝔼} {R c : ℝ} {δ : 𝔼 → ℝ}
    (h : IsTubeRegionBarrier S Ω x₀ R c δ) {γU : freeLoop h.positive}
    {q : C(closedDisk,h.positive)}
    (hq : IsMorreyDisk (canonicalPositiveDomainMetric (euclideanMetric (E := 𝔼)) h.smooth
      h.positive h.mem_positive) γU q) {K : ℝ≥0}
    (huLip : ∀ z z',riemannianEDistOf (canonicalPositiveDomainMetric (euclideanMetric (E := 𝔼))
      h.smooth h.positive h.mem_positive) (q z) (q z')≤(K : ℝ≥0∞)*edist z z')
    {v : ℂ → h.positive} {L : ℝ≥0} {b : ℂ} {r : ℝ} (hbr : ‖b‖+r<1)
    (hv : ∀ z∈closedBall b r,∀ z'∈closedBall b r,
      riemannianEDistOf (canonicalPositiveDomainMetric (euclideanMetric (E := 𝔼)) h.smooth
        h.positive h.mem_positive) (v z) (v z')≤(L : ℝ≥0∞)*edist z z')
    (heq : ∀ z∈sphere b r,v z=diskExtension q z)
    (core : ∀ z∈closedBall b r,δ ((diskExtension q z : h.positive) : 𝔼)=1)
    {t : ℝ} (ht1 : t<1) (lower : ∀ z∈closedBall b r,1-t≤ δ (v z : 𝔼))
    (integrable : IntegrableOn
      (riemannianAreaDensity ((euclideanMetric (E := 𝔼)).restrictOpen h.positive) v) (closedBall b r))
    {saving : ℝ}
    (smaller : riemannianArea ((euclideanMetric (E := 𝔼)).restrictOpen h.positive) v (closedBall b r)≤
      riemannianArea ((euclideanMetric (E := 𝔼)).restrictOpen h.positive) (diskExtension q)
        (closedBall b r)-saving)
    (small : 2*t*riemannianArea ((euclideanMetric (E := 𝔼)).restrictOpen h.positive) (diskExtension q)
      (closedBall b r)< saving) : False := by
  have morrey := hq.area_closedBall_le_of_eqOn_sphere huLip hbr hv heq
  have eqA := canonical_domain_area_core_eq h.smooth h.positive h.mem_positive
    measurableSet_closedBall core
  have leV := canonical_domain_area_near_core_le h.smooth h.positive h.mem_positive ht1 lower integrable
  set A := riemannianArea ((euclideanMetric (E := 𝔼)).restrictOpen h.positive) (diskExtension q)
    (closedBall b r)
  set Av := riemannianArea ((euclideanMetric (E := 𝔼)).restrictOpen h.positive) v (closedBall b r)
  have A0 : 0≤ A := riemannianArea_nonneg _ _ _
  have h1 : 0<1-t := by linarith
  rw [eqA] at morrey
  -- `A ≤ (1-t)⁻² (A - saving)`
  have chain : A≤(1-t)⁻¹^2*(A-saving) :=
    morrey.trans (leV.trans (mul_le_mul_of_nonneg_left smaller (by positivity)))
  have mul : (1-t)^2*A≤ A-saving := by
    have := mul_le_mul_of_nonneg_left chain (show (0:ℝ)≤(1-t)^2 by positivity)
    rwa [← mul_assoc,← mul_pow,mul_inv_cancel₀ h1.ne',one_pow,one_mul] at this
  have expand : (1-t)^2*A=A-2*t*A+t^2*A := by ring
  have nonneg : 0 ≤ t^2*A := mul_nonneg (sq_nonneg t) A0
  linarith

/-- The quadratic-saving form: a Euclidean saving `≥ c₀ε²` against local area
`≤ A₀ε²`, for a replacement within `ε` of the core, is impossible once
`2 C A₀ ε⁴ < c₀`, where `C` is the flatness constant. -/
theorem barrier_metric_quadratic_saving_contradiction {S Ω : Set 𝔼} {x₀ : 𝔼} {R c : ℝ}
    {δ : 𝔼 → ℝ} (h : IsTubeRegionBarrier S Ω x₀ R c δ) {γU : freeLoop h.positive}
    {q : C(closedDisk,h.positive)}
    (hq : IsMorreyDisk (canonicalPositiveDomainMetric (euclideanMetric (E := 𝔼)) h.smooth
      h.positive h.mem_positive) γU q) {K : ℝ≥0}
    (huLip : ∀ z z',riemannianEDistOf (canonicalPositiveDomainMetric (euclideanMetric (E := 𝔼))
      h.smooth h.positive h.mem_positive) (q z) (q z')≤(K : ℝ≥0∞)*edist z z')
    {v : ℂ → h.positive} {L : ℝ≥0} {b : ℂ} {r : ℝ} (hbr : ‖b‖+r<1)
    (hv : ∀ z∈closedBall b r,∀ z'∈closedBall b r,
      riemannianEDistOf (canonicalPositiveDomainMetric (euclideanMetric (E := 𝔼)) h.smooth
        h.positive h.mem_positive) (v z) (v z')≤(L : ℝ≥0∞)*edist z z')
    (heq : ∀ z∈sphere b r,v z=diskExtension q z)
    (core : ∀ z∈closedBall b r,δ ((diskExtension q z : h.positive) : 𝔼)=1)
    {C ρ ε c₀ A₀ : ℝ} (hC : 0≤ C) (hε : 0< ε) (hερ : ε≤ ρ)
    (lowerFlat : ∀ (y : 𝔼) (ε : ℝ),ε≤ ρ → (∃ x,δ x=1 ∧ ‖y-x‖≤ ε) → 1-C*ε^4≤ δ y)
    (near : ∀ z∈closedBall b r,∃ x,δ x=1 ∧ ‖(v z : 𝔼)-x‖≤ ε) (hCε : C*ε^4<1)
    (integrable : IntegrableOn
      (riemannianAreaDensity ((euclideanMetric (E := 𝔼)).restrictOpen h.positive) v) (closedBall b r))
    (areaBound : riemannianArea ((euclideanMetric (E := 𝔼)).restrictOpen h.positive) (diskExtension q)
      (closedBall b r)≤ A₀*ε^2)
    (smaller : riemannianArea ((euclideanMetric (E := 𝔼)).restrictOpen h.positive) v (closedBall b r)≤
      riemannianArea ((euclideanMetric (E := 𝔼)).restrictOpen h.positive) (diskExtension q)
        (closedBall b r)-c₀*ε^2)
    (small : 2*C*A₀*ε^4< c₀) : False := by
  refine barrier_metric_saving_contradiction h hq huLip hbr hv heq core (t := C*ε^4)
    hCε (fun z hz => lowerFlat _ ε hερ (near z hz)) integrable smaller ?_
  have hA := mul_le_mul_of_nonneg_left areaBound (show (0:ℝ)≤2*(C*ε^4) by positivity)
  have e : 2*(C*ε^4)*(A₀*ε^2)=(2*C*A₀*ε^4)*ε^2 := by ring
  have lt := mul_lt_mul_of_pos_right small (show (0:ℝ)< ε^2 by positivity)
  linarith

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.tangentTwoJacobian_conformal_scale
#print axioms TwoAxisHelicoid.canonicalPositiveDomainMetric_areaDensity
#print axioms TwoAxisHelicoid.canonical_domain_area_core_eq
#print axioms TwoAxisHelicoid.canonical_domain_area_near_core_le
#print axioms TwoAxisHelicoid.IsTubeRegionBarrier.near_core_lower
#print axioms TwoAxisHelicoid.barrier_metric_saving_contradiction
#print axioms TwoAxisHelicoid.barrier_metric_quadratic_saving_contradiction
