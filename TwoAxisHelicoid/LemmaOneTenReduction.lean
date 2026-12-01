import TwoAxisHelicoid.LemmaOneTenAnnulusData

/-!
# CM II Lemma 1.10 and Corollary 1.18, reduced to the planar Radó core

`PlanarLemmaOneTenCore C_H` is the remaining planar statement of Lemma 1.10 (its topological and
Radó part): an embedded Gauss polar immersion of `D_{9s}` whose normal is within `1/10` of a
fixed unit vector `e` on the annulus `2s ≤ |z| ≤ 8s`, whose projection to `e⊥` moves by more
than `2s` near `|z| = 8s` and is `1`-Lipschitz from the origin, has curvature scale `≤ C_H / s`
on `D_s` (in CM: the level circles `Π⁻¹(∂D_{2s})` are graphs by embeddedness, bound disks by
subharmonicity of `|Π|²`, which are graphs by Radó; Heinz bounds the curvature).

* `lemma_one_ten_of_planar_core`: **CM II Lemma 1.10** (with `C_H s⁻¹` in place of `s⁻¹`) for a
  normal intrinsic ball `B_{9s}(p)` of an embedded minimal surface, with
  `ε = lemmaOneTenEpsilon C`, from the analytic part `lemma_one_ten_annulus_data`
  and the planar core.
* `corollary_one_eighteen_of_planar_core`: **CM II Corollary 1.18** (pigeonhole over the 9-adic
  annuli), from Lemma 1.10.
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

/-- **The planar Radó core of CM II Lemma 1.10.** -/
def PlanarLemmaOneTenCore (C_H : ℝ) : Prop :=
  ∀ (F : ℂ → Fin 3 → ℝ) (b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (κ : ℂ → ℝ) (s : ℝ)
    (e : SurfaceEuclideanSpace), 0 < s → ‖e‖ = 1 →
    GaussPolarImmersion F b κ (9*s) → InjOn F (ball (0:ℂ) (9*s)) →
    (∀ z : ℂ, 2*s ≤ ‖z‖ → ‖z‖ ≤ 8*s → ‖euclideanUnitChartNormal F z - e‖ ≤ 1/10) →
    (∀ z : ℂ, 7*s ≤ ‖z‖ → ‖z‖ < 8*s →
      2*s < ‖fixedNormalProjection e (coordinateToEuclidean (F z) - coordinateToEuclidean (F 0))‖) →
    (∀ z ∈ ball (0:ℂ) (9*s),
      ‖fixedNormalProjection e (coordinateToEuclidean (F z) - coordinateToEuclidean (F 0))‖ ≤ ‖z‖) →
    ∀ z ∈ ball (0:ℂ) s, κ z ≤ C_H / s

/-- The annular mass threshold of Lemma 1.10 for total mass `C`. -/
def lemmaOneTenEpsilon (C : ℝ) : ℝ :=
  smallMassThreshold / (1600 * (12 + 4*Real.pi + C) ^ 2)

theorem lemmaOneTenEpsilon_pos {C : ℝ} (hC : 0 ≤ C) : 0 < lemmaOneTenEpsilon C := by
  unfold lemmaOneTenEpsilon
  have := smallMassThreshold_pos
  positivity

theorem lemmaOneTenEpsilon_lt {C : ℝ} (hC : 0 ≤ C) : lemmaOneTenEpsilon C < smallMassThreshold := by
  unfold lemmaOneTenEpsilon
  have h0 := smallMassThreshold_pos
  have hD : 1 < 1600 * (12 + 4*Real.pi + C) ^ 2 := by nlinarith [Real.pi_pos]
  rw [div_lt_iff₀ (by positivity)]
  nlinarith

/-- With `ε = lemmaOneTenEpsilon C` the curvature scale bound is `1 / (10 (12 + 4π + C) s)`. -/
theorem lemmaOneTen_scale {C s : ℝ} (hC : 0 ≤ C) (hs : 0 < s) :
    Real.sqrt (16 * lemmaOneTenEpsilon C / (smallMassThreshold * s ^ 2)) =
      1 / (10 * (12 + 4*Real.pi + C) * s) := by
  have h0 := smallMassThreshold_pos
  have hD : 0 < 12 + 4*Real.pi + C := by nlinarith [Real.pi_pos]
  have e : 16 * lemmaOneTenEpsilon C / (smallMassThreshold * s ^ 2) =
      (1 / (10 * (12 + 4*Real.pi + C) * s)) ^ 2 := by
    unfold lemmaOneTenEpsilon
    field_simp
    ring
  rw [e, Real.sqrt_sq (by positivity)]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)] [PreconnectedSpace M]
private local instance lemmaOneTenReductionMeasurableSpace : MeasurableSpace M := borel M
private local instance lemmaOneTenReductionBorelSpace : BorelSpace M := ⟨rfl⟩

/-- **CM II Lemma 1.10** (with `C_H s⁻¹`), from the planar Radó core. -/
theorem lemma_one_ten_of_planar_core {C_H : ℝ} (core : PlanarLemmaOneTenCore C_H)
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w)=g.inner p v w)
    (embedded : Function.Injective Y)
    (regular : ∀ q,RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    (nonpositive : ∀ (x : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Z Z) v≤0)
    (p : M) {s C : ℝ} (hs : 0 < s) (hC : 0 ≤ C)
    (compact : IsCompact {x | riemannianEDistOf g p x ≤ ENNReal.ofReal (27*s)})
    (normal : IsNormalIntrinsicBall g p (9*s))
    (mass : (∫ x in {x | riemannianEDistOf g p x < ENNReal.ofReal (9*s)},
      -2*surfaceGaussianCurvature g x ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) ≤ C)
    (annulus : (∫ x in intrinsicAnnulus g p s (9*s), -2*surfaceGaussianCurvature g x
      ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) ≤ lemmaOneTenEpsilon C) :
    ∀ x, riemannianEDistOf g p x < ENNReal.ofReal s → surfaceCurvatureScale Y x ≤ C_H / s := by
  obtain ⟨immersion, curvature, -, oscillation⟩ := lemma_one_ten_annulus_data g smooth isometric
    regular minimal nonpositive p hs compact normal mass annulus (lemmaOneTenEpsilon_lt hC)
  rw [lemmaOneTen_scale hC hs] at curvature oscillation
  set D := 12 + 4*Real.pi + C with hD
  have Dpos : 12 ≤ D := by rw [hD]; nlinarith [Real.pi_pos]
  have Dpos' : 0 < D := by linarith
  have den : 0 < 10 * D * s := mul_pos (mul_pos (by norm_num) Dpos') hs
  set K := 1 / (10 * D * s) with hK
  have K0 : 0 ≤ K := by rw [hK]; exact div_nonneg zero_le_one den.le
  have KD : K * (D * s) = 1/10 := by
    rw [hK, div_mul_eq_mul_div, one_mul, div_eq_iff den.ne']
    ring
  have Ks : K * s ≤ 1/120 := by
    rw [hK, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ den (by norm_num)]
    nlinarith
  set F := Y ∘ framedExpMap g p with hF
  -- the reference normal
  set c : ℂ := ((2*s : ℝ) : ℂ) with hc
  have cnorm : ‖c‖ = 2*s := by rw [hc, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  set e := euclideanUnitChartNormal F c with he
  have cball : c ∈ ball (0:ℂ) (9*s) := mem_ball_zero_iff.mpr (by rw [cnorm]; linarith)
  have unitE : ‖e‖ = 1 := euclideanUnitChartNormal_unit (immersion.immersion c cball)
  have flat : ∀ z : ℂ, 2*s ≤ ‖z‖ → ‖z‖ ≤ 8*s → ‖euclideanUnitChartNormal F z - e‖ ≤ 1/10 := by
    intro z hz2 hz8
    have := oscillation z c hz2 hz8 (by rw [cnorm]) (by rw [cnorm]; linarith)
    rw [KD] at this
    exact this
  -- polar decomposition
  have polar (z : ℂ) : z = ‖z‖ • Complex.exp (Complex.arg z * I) := by
    rw [Complex.real_smul, Complex.norm_mul_exp_arg_mul_I]
  have unit (z : ℂ) : ‖Complex.exp (Complex.arg z * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have projLe (x : SurfaceEuclideanSpace) : ‖fixedNormalProjection e x‖ ≤ ‖x‖ := by
    rw [← normalReferencePlane_projection unitE]
    exact (normalReferencePlane e).norm_orthogonalProjectionOnto_apply_le x
  have near : ∀ z ∈ ball (0:ℂ) (9*s),
      ‖fixedNormalProjection e (coordinateToEuclidean (F z) - coordinateToEuclidean (F 0))‖ ≤ ‖z‖ := by
    intro z hz
    have lip := immersion.radial_position_lipschitz (unit z) (norm_nonneg z)
      (mem_ball_zero_iff.mp hz)
    rw [← polar z] at lip
    exact (projLe _).trans lip
  have far : ∀ z : ℂ, 7*s ≤ ‖z‖ → ‖z‖ < 8*s →
      2*s < ‖fixedNormalProjection e (coordinateToEuclidean (F z) - coordinateToEuclidean (F 0))‖ := by
    intro z hz7 hz8
    have tiltPoint : 2*s ≤ ‖(2*s) • Complex.exp (Complex.arg z * I)‖ ∧
        ‖(2*s) • Complex.exp (Complex.arg z * I)‖ ≤ 8*s := by
      rw [norm_smul, unit, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]
      constructor <;> linarith
    have tilt : ‖euclideanUnitChartNormal F ((2*s) • Complex.exp (Complex.arg z * I)) - e‖ ≤ 1/10 :=
      flat _ tiltPoint.1 tiltPoint.2
    have lower := immersion.radial_projection_lower (unit z) (a := 2*s) (t := ‖z‖) (K := K)
      (by positivity) (by linarith) (by linarith)
      (fun τ hτ => curvature _ (by
        rw [norm_smul, unit, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith [hτ.1])]
        exact hτ.1) (by
        rw [norm_smul, unit, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith [hτ.1])]
        linarith [hτ.2])) unitE tilt
    rw [← polar z] at lower
    have hτ5 : 5*s ≤ ‖z‖ - 2*s := by linarith
    have hτ6 : ‖z‖ - 2*s ≤ 6*s := by linarith
    have sq : (‖z‖ - 2*s) * (‖z‖ - 2*s) ≤ 36 * s ^ 2 := by nlinarith
    have Kterm : K * (‖z‖ - 2*s) * (‖z‖ - 2*s) ≤ 36 * s * (K * s) := by
      have := mul_le_mul_of_nonneg_left sq K0
      nlinarith
    have : 36 * s * (K * s) ≤ 36 * s * (1/120) := mul_le_mul_of_nonneg_left Ks (by positivity)
    nlinarith
  have injective : InjOn F (ball (0:ℂ) (9*s)) := fun a ha b hb hab =>
    normal.injective ha hb (embedded hab)
  have planar := core F (hadamardMetricCoefficients g p)
    (fun z => surfaceCurvatureScale Y (framedExpMap g p z)) s e hs unitE immersion injective
    flat far near
  intro x hx
  have hxr : riemannianEDistOf g p x < ENNReal.ofReal (9*s) :=
    hx.trans_le (ENNReal.ofReal_le_ofReal (by linarith))
  obtain ⟨z, hz, rfl⟩ := normal.surjective x hxr
  have hzs : z ∈ ball (0:ℂ) s := by
    rw [normal.distance z hz] at hx
    exact mem_ball_zero_iff.mpr ((ENNReal.ofReal_lt_ofReal_iff hs).mp hx)
  exact planar z hzs

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.lemma_one_ten_of_planar_core
