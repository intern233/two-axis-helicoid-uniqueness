import TwoAxisHelicoid.PaperGeneralHalfstableSeparatorPlane
import TwoAxisHelicoid.PaperCompletePlanarParametrization

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Bundle Manifold Complex Metric Topology InnerProductSpace
open scoped Manifold ContDiff Topology RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- An isolated-end stable separator in a positive halfspace fills a
whole affine plane once its radial metric is complete. The original
induced metric is then complete as well, including for immersed domains
with no global embedding or ambient closedness hypothesis. -/
theorem radial_complete_halfstable_minimal_immersion_fills_plane
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    [T2Space M] [SigmaCompactSpace M] [PathConnectedSpace M]
    (Y : M → Fin 3 → ℝ) (sm : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (im : ∀ p, Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) Y p))
    (minimal : ∀ p, coordinateMeanCurvature (Y ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p)=0)
    {n:E3} (unit : ‖n‖=1) (positive : ∀ p,0<⟪coordinateToEuclidean (Y p),n⟫)
    (g rad : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    (actual : ∀ p v w, g.inner p v w=
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) (coordinateToEuclidean ∘ Y) p w))
    (form : ∀ p v w,rad.inner p v w=(‖coordinateToEuclidean (Y p)‖^2)⁻¹*g.inner p v w)
    (complete : RiemannianMetricComplete rad) {k:ℝ} (half:1/2≤k)
    (stable : ∀ u:M→ℝ, ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ u → HasCompactSupport u →
      0 ≤ intrinsicJacobiEnergy g (fun p=>k*(-2*surfaceGaussianCurvature g p)) u) :
    RiemannianMetricComplete g ∧ ∃ h:ℝ,0<h ∧ range (coordinateToEuclidean ∘ Y)={p:E3|⟪p,n⟫=h} := by
  let X := coordinateToEuclidean ∘ Y
  let T := innerSL ℝ n
  have tu : ‖T‖≤1 := by
    apply ((innerSL ℝ).le_opNorm n).trans
    rw [unit,mul_one]
    exact norm_innerSL_le ℝ
  have pos (p:M) : 0<T (X p) := by
    change 0<⟪n, coordinateToEuclidean (Y p)⟫
    rw [real_inner_comm (coordinateToEuclidean (Y p)) n]
    exact positive p
  obtain ⟨h,hp,height⟩ := radial_complete_halfstable_minimal_immersion_has_constant_height
    Y sm im minimal T tu pos g rad actual form complete half stable
  have cg : RiemannianMetricComplete g := by
    apply RiemannianMetricComplete.of_lower complete (c:=h^2) (sq_pos_of_pos hp)
    intro p v
    have lower : h ≤ ‖X p‖ := calc
      h = ‖T (X p)‖ := by rw [show T (X p)=h from height p,Real.norm_of_nonneg hp.le]
      _ ≤ ‖T‖*‖X p‖ := T.le_opNorm _
      _ ≤ 1*‖X p‖ := mul_le_mul_of_nonneg_right tu (norm_nonneg _)
      _ = ‖X p‖ := one_mul _
    have coef : h^2*(‖X p‖^2)⁻¹ ≤ 1 := by
      rw [←div_eq_mul_inv,div_le_one (sq_pos_of_pos (hp.trans_le lower))]
      exact pow_le_pow_left₀ hp.le lower 2
    rw [form]
    calc
      _ = (h^2*(‖X p‖^2)⁻¹)*g.inner p v v := by change h^2 * ((‖X p‖^2)⁻¹ * g.inner p v v) = _; ring
      _ ≤ 1*g.inner p v v := mul_le_mul_of_nonneg_right coef (by
        by_cases hv : v=0
        · simp [hv]
        · exact (g.pos p v hv).le)
      _ = _ := one_mul _
  obtain ⟨F,onto,cover,loc⟩ := radial_complete_positive_minimal_immersion_plane_cover Y sm im minimal T tu pos g rad actual form complete
  let sg := localPullMetric g F loc
  let Z := X ∘ F
  have sx : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) ∞ X := coordinateToEuclidean.contDiff.contMDiff.comp sm
  have sz : ContDiff ℝ ∞ Z := (sx.comp loc.contMDiff).contDiff
  have dx (p:M) : Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) X p) := by
    have sc : ContMDiff 𝓘(ℝ,Fin 3 → ℝ) 𝓘(ℝ,E3) ∞ (⇑coordinateToEuclidean) := coordinateToEuclidean.contDiff.contMDiff
    rw [show X=coordinateToEuclidean ∘ Y from rfl,
      mfderiv_comp p (sc.mdifferentiableAt (by simp)) ((sm p).mdifferentiableAt (by simp)),
      mfderiv_eq_fderiv,coordinateToEuclidean.fderiv]
    exact surfaceCartesianEquiv.symm.injective.comp (im p)
  have chain (z v:ℂ) : fderiv ℝ Z z v =
      mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) X (F z) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) F z v) := by
    have d := mfderiv_comp z ((sx (F z)).mdifferentiableAt (by simp)) (loc.contMDiff.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at d
    exact DFunLike.congr_fun d v
  have iz (z:ℂ) : Injective (fderiv ℝ Z z) := by
    intro u v eq
    rw [chain,chain] at eq
    exact (loc.mfderivToContinuousLinearEquiv (by simp) z).injective (dx _ eq)
  have geom : ∀ z u v, sg.inner z u v=⟪fderiv ℝ Z z u,fderiv ℝ Z z v⟫ := by
    intro z u v
    change (localPullMetric g F loc).inner z u v=_
    rw [localPullMetric_inner,actual]
    exact congrArg₂ (inner ℝ) (chain z u).symm (chain z v).symm
  have fixed (z:ℂ) : ⟪Z z,n⟫=h := (real_inner_comm ..).trans (height (F z))
  have plane := complete_planar_parametrization_range sz iz unit fixed sg geom
    (riemannian_covering_pullback_complete g cg loc cover)
  exact ⟨cg,h,hp,(onto.range_comp X).symm.trans plane⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.radial_complete_halfstable_minimal_immersion_fills_plane
