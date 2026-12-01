import TwoAxisHelicoid.FiniteGaussSurfaceMetric
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Metric.CurveSpeedCalculus

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Bundle Manifold Complex Filter Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal TwoAxisHelicoid.PlateauOperators
open DifferentialGeometry DifferentialGeometry.Geometry

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M]

/-- A radial coordinate segment in a bounded finite Gauss chart has
controlled actual Riemannian length on the immersed surface. -/
theorem finite_gauss_radial_curve_length
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {f : M → EuclideanSpace ℝ (Fin 3)}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) ∞ f)
    (isometric : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) f p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) f p w)=g.inner p v w)
    (Φ : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ M ∞)
    {G : ℂ → ℂ} {X : ℂ → Fin 3 → ℝ} {r B : ℝ}
    (nonnegativeB : 0≤B)
    (domain : ball (0:ℂ) r ⊆ Φ.source)
    (analytic : AnalyticOnNhd ℂ G (ball (0:ℂ) r))
    (bound : ∀ z∈ball (0:ℂ) r,‖G z‖≤B)
    (derivative : ∀ z∈ball (0:ℂ) r,HasFDerivAt X (nullRealDerivative (finiteGaussTriple (G z) 1)) z)
    (same : ∀ z∈ball (0:ℂ) r,f (Φ z)=coordinateToEuclidean (X z))
    {z : ℂ} (inside : z∈ball (0:ℂ) r) :
    ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) 1 (fun t : ℝ => Φ (t • z)) (Icc 0 1) ∧
      riemannianCurveELength g (fun t : ℝ => Φ (t • z)) 0 1≤
        ENNReal.ofReal (((1+B^2)/2)*‖z‖) := by
  let N : TopologicalSpace.Opens ℂ := ⟨ball (0:ℂ) r,isOpen_ball⟩
  have metric := actual_finite_gauss_metric_eq_partialChart g smooth isometric Φ (N := N) domain
    (G := G) (X := X) analytic derivative same
  have segment (t : ℝ) (ht : t∈Icc 0 1) : t • z∈ball (0:ℂ) r := by
    rw [mem_ball_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans_lt (mem_ball_zero_iff.mp inside)
  have lineSmooth : ContDiff ℝ ∞ (fun t : ℝ => t • z) := contDiff_id.smul contDiff_const
  have smoothCurve : ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) 1 (fun t : ℝ => Φ (t • z)) (Icc 0 1) :=
    (Φ.contMDiffOn_toFun.of_le (by simp)).comp
      (lineSmooth.of_le (by simp)).contMDiff.contMDiffOn
      (fun t ht => domain (segment t ht))
  refine ⟨smoothCurve,?_⟩
  have speed (t : ℝ) (ht : t∈Icc 0 1) :
      riemannianCurveSpeed g (fun t : ℝ => Φ (t • z)) t≤((1+B^2)/2)*‖z‖ := by
    have differentiable := Φ.mdifferentiableAt (by simp) (domain (segment t ht))
    have chain := riemannianCurveSpeed_comp g (r := (Φ : ℂ → M)) (v := fun s : ℝ => s • z)
      (t := t) differentiable
      (lineSmooth.differentiable (by simp) t)
    have lineDerivative : deriv (fun s : ℝ => s • z) t=z := by
      simpa only [id_eq,one_smul] using ((hasDerivAt_id t).smul_const z).deriv
    erw [lineDerivative] at chain
    let q : N := ⟨t • z,segment t ht⟩
    have normSqMetric := actualFiniteGaussMetric_normSq N analytic derivative q z
    have innerMetric := partialChartMetric_inner g Φ domain q z z
    rw [metric] at normSqMetric
    have square := innerMetric.symm.trans normSqMetric
    change riemannianCurveSpeed g (fun t : ℝ => Φ (t • z)) t=
      Real.sqrt (g.inner (Φ (t • z)) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ (t • z) z)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ (t • z) z)) at chain
    rw [chain,square,Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (div_nonneg (by linarith [normSq_nonneg (G q)]) (by norm_num)),
      Real.sqrt_sq (norm_nonneg z)]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg z)
    have gaussBound := bound (t • z) (segment t ht)
    have squareBound : normSq (G (t • z))≤B^2 := by
      rw [normSq_eq_norm_sq]
      exact sq_le_sq₀ (norm_nonneg _) nonnegativeB |>.mpr gaussBound
    dsimp only [q]
    linarith
  let C : ℝ≥0 := ⟨((1+B^2)/2)*‖z‖,by positivity⟩
  have estimate := riemannianCurveELength_le g (C := C) speed
  have constant : (C : ℝ≥0∞)=ENNReal.ofReal (((1+B^2)/2)*‖z‖) :=
    ENNReal.ofReal_coe_nnreal.symm
  rw [sub_zero,ENNReal.ofReal_one,mul_one,constant] at estimate
  exact estimate

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.finite_gauss_radial_curve_length
