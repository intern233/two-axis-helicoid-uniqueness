import TwoAxisHelicoid.ImmersionLengthDistance
import TwoAxisHelicoid.StableInteriorCurvature
import Mathlib.Tactic
namespace TwoAxisHelicoid.Paper
open Complex Set Function Bundle Manifold Filter Metric Topology
open scoped ContDiff Manifold Topology RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace
noncomputable section
local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- Ambient displacement is bounded by the intrinsic distance for the
specified smooth isometric immersion. -/
theorem isometric_immersion_edist_le_pullback {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℝ,ℂ) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    {X : M → E3} (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) ∞ X)
    (isometric : ∀ (p : M) (v : TangentSpace 𝓘(ℝ,ℂ) p), inner ℝ
      (mvfderiv 𝓘(ℝ,ℂ) X p v) (mvfderiv 𝓘(ℝ,ℂ) X p v)=g.inner p v v)
    (p q : M) : edist (X p) (X q) ≤ riemannianEDistOf g p q := by
  let : Bundle.RiemannianBundle (TangentSpace 𝓘(ℝ,ℂ) : M → Type _) := ⟨g.toRiemannianMetric⟩
  apply edist_le_riemannianEDist_of_differential_bound (smooth.of_le (by simp)) _ p q
  intro x v
  have hv : ‖v‖=Real.sqrt (g.inner x v v) := by rw [norm_eq_sqrt_real_inner]; rfl
  rw [hv,←isometric,real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]

/-- The intrinsic closed ball cannot escape through the parametrizing
unit circle when the actual boundary image lies beyond the prescribed
ambient radius. No intrinsic completeness assumption is required. -/
theorem compact_intrinsic_subdisk_of_boundary_distance
    (D : TopologicalSpace.Opens ℂ) (hD : (D:Set ℂ)=ball (0:ℂ) 1)
    (Q : C(closedBall (0:ℂ) 1,E3)) (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) D)
    (X : D → E3)
    (extend : ∀ w : D,∀ hw : (w:ℂ)∈closedBall 0 1, X w=Q ⟨w,hw⟩)
    (short : ∀ x y : D, edist (X x) (X y)≤riemannianEDistOf g x y)
    (p : D) {c : E3} {r b : ℝ} (rp : 0≤r) (near : dist (X p) c+r≤b)
    (bd : ∀ w : closedBall (0:ℂ) 1, (w:ℂ)∈sphere 0 1 → b<dist (Q w) c) :
    IsCompact {x : D | riemannianEDistOf g p x≤ENNReal.ofReal r} := by
  let : PreconnectedSpace D := isPreconnected_iff_preconnectedSpace.mp (hD ▸ (convex_ball (0:ℂ) 1).isPreconnected)
  let A := Q ⁻¹' closedBall c b
  let K := (Subtype.val : closedBall (0:ℂ) 1 → ℂ) '' A
  have compact : IsCompact K := ((isClosed_closedBall.preimage Q.continuous).isCompact).image continuous_subtype_val
  have sub : K ⊆ (D : Set ℂ) := by
    rw [hD]
    rintro z ⟨w,hw,rfl⟩
    by_contra fail
    have eq : (w:ℂ)∈sphere 0 1 := le_antisymm w.2 (not_lt.mp fail)
    exact (not_lt_of_ge (show dist (Q w) c≤b from hw)) (bd w eq)
  have hK : IsCompact ((Subtype.val : D→ℂ) ⁻¹' K) :=
    (IsInducing.subtypeVal.isCompact_preimage_iff (by rw [Subtype.range_coe]; exact sub)).mpr compact
  apply hK.of_isClosed_subset (intrinsic_surface_closed_ball_isClosed g p rp)
  intro x hx
  have hxd : (x:ℂ)∈closedBall 0 1 := ball_subset_closedBall (by rw [←hD]; exact x.2)
  refine ⟨⟨x,hxd⟩,?_,rfl⟩
  change dist (Q ⟨x,hxd⟩) c≤b
  rw [←extend x hxd]
  have hsmall : dist (X p) (X x)≤r := by
    have hh := (short p x).trans hx
    rw [edist_dist] at hh
    exact (ENNReal.ofReal_le_ofReal_iff rp).mp hh
  have t := dist_triangle (X x) (X p) c
  rw [dist_comm (X x) (X p)] at t
  linarith
end
end TwoAxisHelicoid.Paper
