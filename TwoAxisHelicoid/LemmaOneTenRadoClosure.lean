import TwoAxisHelicoid.LemmaOneTenRado
import TwoAxisHelicoid.LemmaOneTenTopologyDisk
import TwoAxisHelicoid.LemmaOneTenTopologyCoordinates
import TwoAxisHelicoid.CorollaryOneEighteen

/-!
# CM II Lemma 1.10 and Corollary 1.18: the planar core is proved

The topological steps T1–T5 (`GaussPolarImmersion.lemma110_top_level_disk`, TwoAxisHelicoid/LemmaOneTenTopology*)
give the output `lemma110_rado_level_disk_topology` required by the Radó/Heinz steps
(`lemma110_rado_level_disk_topology_holds`). Hence:

* `lemma110_rado_planar_core_holds : PlanarLemmaOneTenCore 3072`;
* `lemma110_rado_lemma_one_ten`: **CM II Lemma 1.10** for a normal intrinsic ball `B_{9s}(p)` of an
  embedded minimal surface (with `3072 s⁻¹` in place of `s⁻¹`), by `lemma_one_ten_of_planar_core`;
* `lemma110_rado_corollary_one_eighteen`: **CM II Corollary 1.18**, by
  `corollary_one_eighteen_of_planar_core`.

"`B_{9s}` is a disk" remains the hypothesis `IsNormalIntrinsicBall` (step S3).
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

/-- **Steps T1–T5 hold**: the output of `lemma110_top_level_disk` in the form used by the Radó and
Heinz steps. -/
theorem lemma110_rado_level_disk_topology_holds : lemma110_rado_level_disk_topology := by
  intro F b κ s e hs unit immersion injective flat far near
  obtain ⟨Ω, Γ, -, -, lift, -, ⟨P, hP⟩, -, openΩ, connectedΩ, -, frontierΩ, -, sub7, ballΩ, -, -⟩ :=
    immersion.lemma110_top_level_disk hs unit injective flat far near
  have isometric : ∀ x, ‖lemma110TopPlane unit x‖ = ‖fixedNormalProjection e x‖ :=
    lemma110_top_plane_norm unit
  refine ⟨Ω, openΩ, connectedΩ.isPreconnected,
    subset_closure.trans (sub7.trans (ball_subset_ball (by linarith))),
    ballΩ (mem_ball_self (by linarith)), ?_, ?_, ?_⟩
  · intro z hz
    rw [frontierΩ] at hz
    obtain ⟨t, rfl⟩ := hz
    rw [← lemma110_top_projection_norm unit, lift, norm_circleMap_zero, abs_of_pos (by linarith)]
  · intro z₁ h₁ z₂ h₂ heq
    rw [frontierΩ] at h₁ h₂
    have hc : lemma110TopProjection unit F z₁ = lemma110TopProjection unit F z₂ :=
      (lemma110_top_coordinate_eq_iff isometric
        (coordinateToEuclidean (F z₁) - coordinateToEuclidean (F 0))
        (coordinateToEuclidean (F z₂) - coordinateToEuclidean (F 0))).mpr heq
    have hPeq : P ⟨z₁, h₁⟩ = P ⟨z₂, h₂⟩ := Subtype.ext (by rw [hP, hP]; exact hc)
    exact congrArg Subtype.val (P.injective hPeq)
  · intro x hx hnorm
    have fixed : fixedNormalProjection e x = x := by
      rw [lemma110_rado_fixedNormalProjection_apply, real_inner_comm, hx, zero_smul, sub_zero]
    have hw : lemma110TopPlane unit x ∈ sphere (0:ℂ) (2*s) := by
      rw [mem_sphere_zero_iff_norm, isometric, fixed, hnorm]
    refine ⟨(P.symm ⟨lemma110TopPlane unit x, hw⟩ : ℂ), ?_, ?_⟩
    · rw [frontierΩ]
      exact (P.symm ⟨_, hw⟩).2
    · have h1 : lemma110TopProjection unit F (P.symm ⟨lemma110TopPlane unit x, hw⟩ : ℂ) =
          lemma110TopPlane unit x := by
        rw [← hP, P.apply_symm_apply]
      have h2 := (lemma110_top_coordinate_eq_iff isometric
        (coordinateToEuclidean (F (P.symm ⟨lemma110TopPlane unit x, hw⟩ : ℂ)) -
          coordinateToEuclidean (F 0)) x).mp h1
      rw [fixed] at h2
      exact h2

/-- **The planar Radó core of CM II Lemma 1.10 holds**, with the Heinz constant `C_H = 3072`. -/
theorem lemma110_rado_planar_core_holds : PlanarLemmaOneTenCore 3072 :=
  lemma110_rado_planar_core lemma110_rado_level_disk_topology_holds

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)] [PreconnectedSpace M]
private local instance lemma110RadoClosureMeasurableSpace : MeasurableSpace M := borel M
private local instance lemma110RadoClosureBorelSpace : BorelSpace M := ⟨rfl⟩

/-- **CM II Lemma 1.10** (with `3072 s⁻¹` in place of `s⁻¹`) for a normal intrinsic ball
`B_{9s}(p)` of an embedded nonpositively curved minimal surface, with `ε = lemmaOneTenEpsilon C`. -/
theorem lemma110_rado_lemma_one_ten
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
    ∀ x, riemannianEDistOf g p x < ENNReal.ofReal s → surfaceCurvatureScale Y x ≤ 3072 / s :=
  lemma_one_ten_of_planar_core lemma110_rado_planar_core_holds g smooth isometric embedded regular
    minimal nonpositive p hs hC compact normal mass annulus

/-- **CM II Corollary 1.18** (with constants): if every `B_s(x)`, `x ∈ B_s(p)`, is a normal
intrinsic ball and `∫_{B_{2s}(p)} |A|² ≤ C_I`, then `κ² ≤ C_P s⁻²` on `B_s(p)`. -/
theorem lemma110_rado_corollary_one_eighteen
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
    {C_I : ℝ} (hCI : 0 ≤ C_I) :
    ∃ C_P : ℝ, ∀ (p : M) (s : ℝ), 0 < s →
      IsCompact {x | riemannianEDistOf g p x ≤ ENNReal.ofReal (4*s)} →
      (∀ x, riemannianEDistOf g p x < ENNReal.ofReal s → IsNormalIntrinsicBall g x s) →
      (∫ x in {x | riemannianEDistOf g p x < ENNReal.ofReal (2*s)},
        -2*surfaceGaussianCurvature g x ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) ≤ C_I →
      ∀ x, riemannianEDistOf g p x < ENNReal.ofReal s →
        surfaceCurvatureScale Y x ^ 2 ≤ C_P / s ^ 2 :=
  corollary_one_eighteen_of_planar_core lemma110_rado_planar_core_holds (by norm_num) g smooth
    isometric embedded regular minimal nonpositive hCI

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.lemma110_rado_level_disk_topology_holds
#print axioms TwoAxisHelicoid.lemma110_rado_planar_core_holds
#print axioms TwoAxisHelicoid.lemma110_rado_lemma_one_ten
#print axioms TwoAxisHelicoid.lemma110_rado_corollary_one_eighteen
