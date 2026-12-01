import TwoAxisHelicoid.LemmaOneTenAnnulusData
import TwoAxisHelicoid.FiniteExponentialPathLift
import TwoAxisHelicoid.FiniteExponentialDistance
import TwoAxisHelicoid.IntrinsicSurfaceMetric

/-!
# Normal intrinsic balls from injectivity of the exponential map

`IsNormalIntrinsicBall g p r` (`TwoAxisHelicoid/LemmaOneTenAnnulusData.lean`) has three fields: `exp_p` is
injective on `D_r`, `d(p, exp_p z) = |z|` on `D_r`, and `exp_p (D_r) ⊇ B_r(p)`. For a surface with
nonpositive curvature and a compact closed intrinsic ball of some radius `R ≥ r`, the last two
fields follow from the first (`normal_intrinsic_ball_of_injOn`):

* every `C¹` curve from `p` of length `L < r` lifts through `exp_p` to a curve in `D̄_L`
  (`finite_exponential_short_curve_lift`: no conjugate points, plus the Gauss lemma), which
  gives `B_ρ(p) ⊆ exp_p (D_ρ)` for every `ρ ≤ R` (`normal_intrinsic_ball_exists_preimage`);
* if `d(p, exp_p z) < |z|`, a short curve to `exp_p z` lifts to some `w ∈ D_{|z|}` with
  `exp_p w = exp_p z`, so injectivity forces `w = z`, a contradiction.

Under these hypotheses a normal ball is therefore the same as a ball on which `exp_p` is injective,
i.e. a ball disjoint from the cut locus of `p` (the hypothesis of CM II Lemma 1.1).
`normal_intrinsic_ball_nine_of_injOn` and `normal_intrinsic_ball_cover_of_injOn` produce the two
normal-ball hypotheses consumed by `lemma_one_ten_of_planar_core` and
`corollary_one_eighteen_of_planar_core`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Bundle Manifold Complex Filter Metric MeasureTheory Topology
open scoped Manifold ContDiff Topology RealInnerProductSpace TwoAxisHelicoid.PlateauOperators
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
  DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)]

/-- **The exponential image covers the intrinsic ball.** If the closed intrinsic ball of radius
`R` is compact and the curvature is nonpositive, then every point at intrinsic distance `< ρ ≤ R`
from `p` is `exp_p z` for some `|z| < ρ`. No injectivity of `exp_p` is used. -/
theorem normal_intrinsic_ball_exists_preimage
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M) {R ρ : ℝ}
    (compact : IsCompact {x | riemannianEDistOf g p x ≤ ENNReal.ofReal R})
    (nonpositive : ∀ (x : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Z Z) v ≤ 0)
    (hρ : ρ ≤ R) {x : M} (hx : riemannianEDistOf g p x < ENNReal.ofReal ρ) :
    ∃ z ∈ ball (0:ℂ) ρ, framedExpMap g p z = x := by
  have domain : ∀ z ∈ ball (0:ℂ) ρ, normalFrame g p z ∈ expDomain g p := fun z hz =>
    framed_exp_domain_of_compact_distance_ball g p compact (ball_subset_ball hρ hz)
  let : RiemannianBundle (TangentSpace 𝓘(ℝ,ℂ) : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hx' : Manifold.riemannianEDist 𝓘(ℝ,ℂ) p x < ENNReal.ofReal ρ := hx
  obtain ⟨γ, γ0, γ1, γsmooth, γlength⟩ := Manifold.exists_lt_of_riemannianEDist_lt hx'
  have finite : Manifold.pathELength 𝓘(ℝ,ℂ) γ 0 1 ≠ ⊤ := ne_top_of_lt γlength
  obtain ⟨L, L0, eqL⟩ : ∃ L : ℝ, 0 ≤ L ∧ Manifold.pathELength 𝓘(ℝ,ℂ) γ 0 1 = ENNReal.ofReal L :=
    ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal finite).symm⟩
  have Lρ : L < ρ := by
    rw [eqL] at γlength
    exact (ENNReal.ofReal_lt_ofReal_iff'.mp γlength).1
  have length : riemannianCurveELength g γ 0 1 ≤ ENNReal.ofReal L := by
    rw [riemannianCurveELength_eq_pathELength]
    exact eqL.le
  obtain ⟨η, -, -, range, equal⟩ := finite_exponential_short_curve_lift g p L0 Lρ zero_le_one
    domain nonpositive γsmooth γ0 length
  refine ⟨η 1, closedBall_subset_ball Lρ (range (right_mem_Icc.mpr zero_le_one)), ?_⟩
  rw [equal 1 (right_mem_Icc.mpr zero_le_one), γ1]

/-- **A ball disjoint from the cut locus is a normal intrinsic ball.** For nonpositive curvature
and a compact closed intrinsic ball of radius `R ≥ r`, injectivity of `exp_p` on `D_r` gives
`d(p, exp_p z) = |z|` on `D_r` and `B_r(p) ⊆ exp_p (D_r)`. -/
theorem normal_intrinsic_ball_of_injOn
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M) {r R : ℝ}
    (compact : IsCompact {x | riemannianEDistOf g p x ≤ ENNReal.ofReal R})
    (nonpositive : ∀ (x : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Z Z) v ≤ 0)
    (hr : r ≤ R) (injective : InjOn (framedExpMap g p) (ball (0:ℂ) r)) :
    IsNormalIntrinsicBall g p r := by
  have domain : ∀ z ∈ ball (0:ℂ) r, normalFrame g p z ∈ expDomain g p := fun z hz =>
    framed_exp_domain_of_compact_distance_ball g p compact (ball_subset_ball hr hz)
  refine ⟨injective, ?_, fun x hx =>
    normal_intrinsic_ball_exists_preimage g p compact nonpositive hr hx⟩
  intro z hz
  have hzr : ‖z‖ < r := mem_ball_zero_iff.mp hz
  apply le_antisymm (finite_exponential_distance_le_norm g p domain hz)
  by_contra short
  rw [not_le] at short
  obtain ⟨w, hw, same⟩ := normal_intrinsic_ball_exists_preimage g p compact nonpositive
    (hzr.le.trans hr) short
  have hwr : w ∈ ball (0:ℂ) r := ball_subset_ball hzr.le hw
  rw [injective hwr hz same, mem_ball_zero_iff] at hw
  exact lt_irrefl _ hw

/-- The normal-ball hypothesis of `lemma_one_ten_of_planar_core` (`B_{9s}(p)`, with the closed
`27 s`-ball compact), from injectivity of `exp_p` on `D_{9s}`. -/
theorem normal_intrinsic_ball_nine_of_injOn
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M) {s : ℝ} (hs : 0 < s)
    (compact : IsCompact {x | riemannianEDistOf g p x ≤ ENNReal.ofReal (27*s)})
    (nonpositive : ∀ (x : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Z Z) v ≤ 0)
    (injective : InjOn (framedExpMap g p) (ball (0:ℂ) (9*s))) :
    IsNormalIntrinsicBall g p (9*s) :=
  normal_intrinsic_ball_of_injOn g p compact nonpositive (by linarith) injective

omit [SigmaCompactSpace M] [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)] in
/-- The closed intrinsic ball of radius `R` around a point of `B_a(p)` lies in the closed ball of
radius `a + R` around `p`; in particular it is compact when the latter is. -/
theorem normal_intrinsic_ball_compact_of_near [PreconnectedSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {p x : M} {a R : ℝ} (ha : 0 ≤ a) (hR : 0 ≤ R)
    (compact : IsCompact {y | riemannianEDistOf g p y ≤ ENNReal.ofReal (a + R)})
    (near : riemannianEDistOf g p x < ENNReal.ofReal a) :
    IsCompact {y | riemannianEDistOf g x y ≤ ENNReal.ofReal R} := by
  refine compact.of_isClosed_subset (intrinsic_surface_closed_ball_isClosed g x hR) ?_
  intro y hy
  change riemannianEDistOf g x y ≤ ENNReal.ofReal R at hy
  change riemannianEDistOf g p y ≤ ENNReal.ofReal (a + R)
  rw [ENNReal.ofReal_add ha hR]
  exact (riemannianEDistOf_triangle g p x y).trans (add_le_add near.le hy)

/-- The normal-ball hypothesis of `corollary_one_eighteen_of_planar_core` (every `B_s(x)`,
`x ∈ B_s(p)`, with the closed `4 s`-ball around `p` compact), from injectivity of each `exp_x`
on `D_s`. -/
theorem normal_intrinsic_ball_cover_of_injOn [PreconnectedSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M) {s : ℝ} (hs : 0 < s)
    (compact : IsCompact {x | riemannianEDistOf g p x ≤ ENNReal.ofReal (4*s)})
    (nonpositive : ∀ (x : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Z Z) v ≤ 0)
    (injective : ∀ x, riemannianEDistOf g p x < ENNReal.ofReal s →
      InjOn (framedExpMap g x) (ball (0:ℂ) s)) :
    ∀ x, riemannianEDistOf g p x < ENNReal.ofReal s → IsNormalIntrinsicBall g x s := by
  intro x hx
  have compactX : IsCompact {y | riemannianEDistOf g x y ≤ ENNReal.ofReal (3*s)} :=
    normal_intrinsic_ball_compact_of_near g hs.le (by positivity)
      (by rwa [show s + 3*s = 4*s by ring]) hx
  exact normal_intrinsic_ball_of_injOn g x compactX nonpositive (by linarith) (injective x hx)

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.normal_intrinsic_ball_exists_preimage
#print axioms TwoAxisHelicoid.normal_intrinsic_ball_of_injOn
#print axioms TwoAxisHelicoid.normal_intrinsic_ball_nine_of_injOn
#print axioms TwoAxisHelicoid.normal_intrinsic_ball_compact_of_near
#print axioms TwoAxisHelicoid.normal_intrinsic_ball_cover_of_injOn
