import TwoAxisHelicoid.CorollaryOneEighteen

/-!
# CM II Corollary 1.18 with an explicit constant independent of the surface

`corollary_one_eighteen_of_planar_core` states `∃ C_P` after the surface `(M, g, Y)` has been fixed,
so its constant may a priori depend on the surface. In CM II the constant depends only on the
total curvature bound `C_I`. This file proves the corollary with the explicit constant

  `lemma110AssemblyCorollaryConstant C_H C_I = (C_H · 9^N)²`,
  `N = lemma110AssemblyAnnuliCount C_I = ⌈C_I / ε(C_I)⌉₊ + 1`, `ε = lemmaOneTenEpsilon`,

for every surface at once (`lemma110_assembly_corollary_one_eighteen_of_core`). The proof is the
pigeonhole over the 9-adic annuli `B_{9^{-k} s}(x) ∖ B_{9^{-k-1} s}(x)` of
`corollary_one_eighteen_of_planar_core`, unchanged.

`lemma110_assembly_planar_core_mono`: the planar core is monotone in the Heinz constant `C_H`.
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

/-- The planar Radó core of Lemma 1.10 is monotone in its Heinz constant. -/
theorem lemma110_assembly_planar_core_mono {C C' : ℝ} (core : PlanarLemmaOneTenCore C)
    (le : C ≤ C') : PlanarLemmaOneTenCore C' := by
  intro F b κ s e hs unit immersion injective flat far near z hz
  exact (core F b κ s e hs unit immersion injective flat far near z hz).trans
    (div_le_div_of_nonneg_right le hs.le)

/-- The number `N = ⌈C_I / ε(C_I)⌉₊ + 1` of 9-adic annuli in the pigeonhole of CM II
Corollary 1.18 for the total curvature bound `C_I`. -/
def lemma110AssemblyAnnuliCount (C_I : ℝ) : ℕ := ⌈C_I / lemmaOneTenEpsilon C_I⌉₊ + 1

/-- The explicit constant `C_P = (C_H 9^N)²` of CM II Corollary 1.18; it depends only on the Heinz
constant `C_H` of the planar core and on the total curvature bound `C_I`. -/
def lemma110AssemblyCorollaryConstant (C_H C_I : ℝ) : ℝ :=
  (C_H * 9 ^ lemma110AssemblyAnnuliCount C_I) ^ 2

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)] [PreconnectedSpace M]
private local instance lemma110AssemblyCorollaryMeasurableSpace : MeasurableSpace M := borel M
private local instance lemma110AssemblyCorollaryBorelSpace : BorelSpace M := ⟨rfl⟩

/-- **CM II Corollary 1.18 with the explicit constant `lemma110AssemblyCorollaryConstant C_H C_I`**,
from the planar Radó core with Heinz constant `C_H`: if every `B_s(x)`, `x ∈ B_s(p)`, is a normal
intrinsic ball, `B̄_{4s}(p)` is compact and `∫_{B_{2s}(p)} |A|² ≤ C_I`, then `κ² ≤ C_P s⁻²` on
`B_s(p)`. -/
theorem lemma110_assembly_corollary_one_eighteen_of_core {C_H : ℝ}
    (core : PlanarLemmaOneTenCore C_H) (hCH : 0 ≤ C_H) (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    {Y : M → Fin 3 → ℝ}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w)=g.inner p v w)
    (embedded : Function.Injective Y)
    (regular : ∀ q,RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    (nonpositive : ∀ (x : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Z Z) v≤0)
    {C_I : ℝ} (hCI : 0 ≤ C_I) (p : M) {s : ℝ} (hs : 0 < s)
    (compact : IsCompact {x | riemannianEDistOf g p x ≤ ENNReal.ofReal (4*s)})
    (normal : ∀ x, riemannianEDistOf g p x < ENNReal.ofReal s → IsNormalIntrinsicBall g x s)
    (mass : (∫ x in {x | riemannianEDistOf g p x < ENNReal.ofReal (2*s)},
      -2*surfaceGaussianCurvature g x ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) ≤ C_I) :
    ∀ x, riemannianEDistOf g p x < ENNReal.ofReal s →
      surfaceCurvatureScale Y x ^ 2 ≤ lemma110AssemblyCorollaryConstant C_H C_I / s ^ 2 := by
  set ε := lemmaOneTenEpsilon C_I with hε
  have εpos : 0 < ε := lemmaOneTenEpsilon_pos hCI
  set N : ℕ := ⌈C_I / ε⌉₊ + 1 with hN
  have Npos : (0:ℝ) < N := by rw [hN]; positivity
  have share : C_I / N ≤ ε := by
    rw [div_le_iff₀ Npos]
    have := Nat.le_ceil (C_I / ε)
    have h1 : C_I / ε ≤ N := by rw [hN]; push_cast; linarith
    rw [div_le_iff₀ εpos] at h1
    linarith
  have constant : lemma110AssemblyCorollaryConstant C_H C_I = (C_H * 9 ^ N) ^ 2 := rfl
  intro x hx
  let := intrinsicSurfaceMetric g
  have hd (a b : M) : riemannianEDistOf g a b = ENNReal.ofReal (dist a b) := by
    rw [← intrinsicSurfaceMetric_edist, edist_dist]
  have hxs : dist p x < s := by
    rw [hd] at hx
    exact (ENNReal.ofReal_lt_ofReal_iff hs).mp hx
  -- the 9-adic annuli around `x`
  let A : ℕ → Set M := fun k => intrinsicAnnulus g x (s / 9 ^ (k+1)) (s / 9 ^ k)
  have pow_pos9 (k : ℕ) : (0:ℝ) < 9 ^ k := by positivity
  have inBall : ∀ k, A k ⊆ {y | riemannianEDistOf g x y < ENNReal.ofReal s} := by
    intro k y hy
    refine hy.2.trans_le (ENNReal.ofReal_le_ofReal ?_)
    exact div_le_self hs.le (one_le_pow₀ (by norm_num))
  have ballSub : {y | riemannianEDistOf g x y < ENNReal.ofReal s} ⊆
      {y | riemannianEDistOf g p y < ENNReal.ofReal (2*s)} := by
    intro y hy
    change riemannianEDistOf g x y < ENNReal.ofReal s at hy
    change riemannianEDistOf g p y < ENNReal.ofReal (2*s)
    rw [hd] at hy ⊢
    rw [ENNReal.ofReal_lt_ofReal_iff hs] at hy
    rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    linarith [dist_triangle p x y]
  have twoSub : {y | riemannianEDistOf g p y < ENNReal.ofReal (2*s)} ⊆
      {y | riemannianEDistOf g p y ≤ ENNReal.ofReal (4*s)} := fun y hy =>
    (show riemannianEDistOf g p y < ENNReal.ofReal (2*s) from hy).le.trans
      (ENNReal.ofReal_le_ofReal (by linarith))
  have finite := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := 𝓘(ℝ,ℂ)) (M := M) g
  have integrable4 : IntegrableOn (fun y => -2*surfaceGaussianCurvature g y)
      {y | riemannianEDistOf g p y ≤ ENNReal.ofReal (4*s)}
      (riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) :=
    (continuous_const.mul (surfaceGaussianCurvature_continuous g)).continuousOn.integrableOn_compact
      compact
  have nonneg (S : Set M) : 0 ≤ᵐ[(riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g).restrict S]
      (fun y => -2*surfaceGaussianCurvature g y) :=
    Eventually.of_forall fun y => by
      change (0:ℝ)≤-2*surfaceGaussianCurvature g y
      linarith [surface_gaussian_nonpositive g nonpositive y]
  -- the annuli are disjoint
  have disjoint : Set.Pairwise (↑(Finset.range N)) (Disjoint on A) := by
    intro i _ j _ hij
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · rw [Function.onFun, Set.disjoint_left]
      intro y hyi hyj
      have upper : s / 9 ^ j ≤ s / 9 ^ (i+1) :=
        div_le_div_of_nonneg_left hs.le (pow_pos9 _) (pow_le_pow_right₀ (by norm_num) hlt)
      have := hyj.2.trans_le (ENNReal.ofReal_le_ofReal upper)
      exact (not_le.mpr this) hyi.1
    · rw [Function.onFun, Set.disjoint_left]
      intro y hyi hyj
      have upper : s / 9 ^ i ≤ s / 9 ^ (j+1) :=
        div_le_div_of_nonneg_left hs.le (pow_pos9 _) (pow_le_pow_right₀ (by norm_num) hlt)
      have := hyi.2.trans_le (ENNReal.ofReal_le_ofReal upper)
      exact (not_le.mpr this) hyj.1
  have integrableA : ∀ k ∈ Finset.range N, IntegrableOn (fun y => -2*surfaceGaussianCurvature g y)
      (A k) (riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) :=
    fun k _ => integrable4.mono_set ((inBall k).trans (ballSub.trans twoSub))
  have sum := integral_biUnion_finset (μ := riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g)
    (f := fun y => -2*surfaceGaussianCurvature g y) (Finset.range N)
    (fun k _ => intrinsicAnnulus_measurableSet g x _ _) disjoint integrableA
  have unionSub : (⋃ k ∈ Finset.range N, A k) ⊆
      {y | riemannianEDistOf g p y < ENNReal.ofReal (2*s)} := by
    intro y hy
    simp only [mem_iUnion] at hy
    obtain ⟨k, _, hk⟩ := hy
    exact ballSub (inBall k hk)
  have unionMass : (∫ y in ⋃ k ∈ Finset.range N, A k, -2*surfaceGaussianCurvature g y
      ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) ≤ C_I :=
    (setIntegral_mono_set (integrable4.mono_set twoSub) (nonneg _) unionSub.eventuallyLE).trans
      mass
  rw [sum] at unionMass
  have pigeon : ∃ k ∈ Finset.range N,
      (∫ y in A k, -2*surfaceGaussianCurvature g y
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) ≤ C_I / N := by
    apply Finset.exists_le_of_sum_le ⟨0, Finset.mem_range.mpr (by rw [hN]; omega)⟩
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ Npos.ne']
    exact unionMass
  obtain ⟨k, hk, hmass⟩ := pigeon
  -- Lemma 1.10 at the scale `s' = s / 9^(k+1)`
  set s' := s / 9 ^ (k+1) with hs'
  have s'pos : 0 < s' := div_pos hs (pow_pos9 _)
  have nine : 9 * s' = s / 9 ^ k := by
    rw [hs', pow_succ]
    field_simp
  have small9 : 9 * s' ≤ s := by rw [nine]; exact div_le_self hs.le (one_le_pow₀ (by norm_num))
  have compactX : IsCompact {y | riemannianEDistOf g x y ≤ ENNReal.ofReal (27*s')} := by
    refine compact.of_isClosed_subset (intrinsic_surface_closed_ball_isClosed g x (by positivity)) ?_
    intro y hy
    change riemannianEDistOf g x y ≤ ENNReal.ofReal (27*s') at hy
    change riemannianEDistOf g p y ≤ ENNReal.ofReal (4*s)
    rw [hd] at hy ⊢
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at hy
    exact ENNReal.ofReal_le_ofReal (by linarith [dist_triangle p x y])
  have massX : (∫ y in {y | riemannianEDistOf g x y < ENNReal.ofReal (9*s')},
      -2*surfaceGaussianCurvature g y ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) ≤ C_I := by
    have sub : {y | riemannianEDistOf g x y < ENNReal.ofReal (9*s')} ⊆
        {y | riemannianEDistOf g p y < ENNReal.ofReal (2*s)} := by
      intro y hy
      apply ballSub
      exact (show riemannianEDistOf g x y < ENNReal.ofReal (9*s') from hy).trans_le
        (ENNReal.ofReal_le_ofReal small9)
    exact (setIntegral_mono_set (integrable4.mono_set twoSub) (nonneg _) sub.eventuallyLE).trans mass
  have annulusX : (∫ y in intrinsicAnnulus g x s' (9*s'), -2*surfaceGaussianCurvature g y
      ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) ≤ lemmaOneTenEpsilon C_I := by
    rw [nine]
    exact hmass.trans share
  have lemma110 := lemma_one_ten_of_planar_core core g smooth isometric embedded regular minimal
    nonpositive x s'pos hCI compactX ((normal x hx).mono small9) massX annulusX
  have self : riemannianEDistOf g x x < ENNReal.ofReal s' := by
    rw [hd, dist_self, ENNReal.ofReal_zero]
    exact ENNReal.ofReal_pos.mpr s'pos
  have bound := lemma110 x self
  have hk' : k + 1 ≤ N := Finset.mem_range.mp hk
  have scale : C_H / s' ≤ C_H * 9 ^ N / s := by
    rw [hs', div_div_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hs.le
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hk') hCH
  have κ0 := surfaceCurvatureScale_nonnegative Y x
  have final : surfaceCurvatureScale Y x ≤ C_H * 9 ^ N / s := bound.trans scale
  rw [constant]
  calc surfaceCurvatureScale Y x ^ 2 ≤ (C_H * 9 ^ N / s) ^ 2 := pow_le_pow_left₀ κ0 final 2
    _ = (C_H * 9 ^ N) ^ 2 / s ^ 2 := by rw [div_pow]

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.lemma110_assembly_planar_core_mono
#print axioms TwoAxisHelicoid.lemma110_assembly_corollary_one_eighteen_of_core
