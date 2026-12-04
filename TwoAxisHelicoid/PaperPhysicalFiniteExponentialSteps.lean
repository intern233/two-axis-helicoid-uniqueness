import TwoAxisHelicoid.PaperLocalPhysicalGeodesicAcceleration
import TwoAxisHelicoid.PaperFiniteGeodesicChordErrors
import TwoAxisHelicoid.FiniteExponentialDistance
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Exponential.Radial
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Topology Metric Manifold Bundle
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Geodesic DifferentialGeometry.Geometry.Riemannian.Exponential
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

variable {M:Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
  [T2Space M] [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)] [SigmaCompactSpace M]

/-- The ordinary radial exponential realizes a physical step in a prescribed
tangent direction in the actual sheet. The step, its final tangent, and the
whole chord have quantitative estimates using curvature on just one ball. -/
theorem actual_radial_exponential_step_with_curvature_control
    (g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (Y:M→Fin 3→ℝ)
    (smooth:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3→ℝ) ∞ Y)
    (isometric:∀ p v w,inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w)=g.inner p v w)
    (regular:∀ q,RegularImmersionChart Y (chartAt ℂ q))
    (minimal:∀ q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    (p:M) {R C:ℝ} (compact:IsCompact {q|riemannianEDistOf g p q≤ENNReal.ofReal R})
    (z:ℂ) (inside:‖z‖<R)
    (curv:∀ q,riemannianEDistOf g p q≤ENNReal.ofReal ‖z‖ → surfaceCurvatureScale Y q≤C) :
    let u:=fun t:ℝ=>framedExpMap g p (t • z)
    let Z:=(coordinateToEuclidean ∘ Y) ∘ u
    u 0=p ∧ ∀ t∈Icc (0:ℝ) 1,
      riemannianEDistOf g p (u t)≤ENNReal.ofReal (t*‖z‖) ∧
      ‖deriv Z t‖=‖z‖ ∧ ‖deriv Z t-deriv Z 0‖≤C*‖z‖^2*t ∧
      ‖Z t-(Z 0+t • deriv Z 0)‖≤C*‖z‖^2*t := by
  let _:NeZero (Module.finrank ℝ ℂ):=⟨ne_of_gt Module.finrank_pos⟩
  intro u Z
  let P:=coordinateToEuclidean ∘ Y
  have sp:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) ∞ P:=coordinateToEuclidean.contDiff.contMDiff.comp smooth
  have dom (w:ℂ) (hw:w∈ball 0 R):=framed_exp_domain_of_compact_distance_ball g p compact hw
  have i (t) (ht:t∈Icc (0:ℝ) 1):t • z∈ball (0:ℂ) R:=smul_mem_centered_ball_of_mem_unit_interval (mem_ball_zero_iff.mpr inside) ht
  have ds (t) (ht:t∈Icc (0:ℝ) 1):ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) ∞ u t:=
    (contMDiffAt_framedExpMap g p (dom _ (i t ht))).comp (f:=fun s:ℝ=>s • z) t
      (show ContDiffAt ℝ ∞ (fun s:ℝ=>s • z) t from contDiffAt_id.smul contDiffAt_const).contMDiffAt
  have sz (t) (ht:t∈Icc (0:ℝ) 1):ContDiffAt ℝ 2 Z t:=contMDiffAt_iff_contDiffAt.mp (((sp _).comp t (ds t ht)).of_le (by simp))
  have distbd (t) (ht:t∈Icc (0:ℝ) 1):riemannianEDistOf g p (u t)≤ENNReal.ofReal (t*‖z‖):=by
    have h:=finite_exponential_distance_le_norm g p dom (i t ht)
    simpa only [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1] using h
  have speed (t) (ht:t∈Icc (0:ℝ) 1):‖deriv Z t‖=‖z‖:=by
    let v:=mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) u t (1:ℝ)
    have tangent:mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) P (u t) v=deriv Z t:=by
      have ch:=mvfderiv_comp t ((sp _).mdifferentiableAt (by simp)) ((ds t ht).mdifferentiableAt (by simp))
      rw [mvfderiv_eq_fderiv] at ch
      exact (DFunLike.congr_fun ch (1:ℝ)).symm
    have a:=finite_exponential_radial_speed g p (dom _ (i t ht))
    change Real.sqrt (g.inner (u t) v v)=‖z‖ at a
    have field:=isometric (u t) v v
    have id:=congrArg₂ (fun x y:SurfaceEuclideanSpace=>inner ℝ x y) tangent tangent
    have val:g.inner (u t) v v=‖deriv Z t‖^2:=field.symm.trans (id.trans (real_inner_self_eq_norm_sq _))
    rwa [val,Real.sqrt_sq (norm_nonneg _)] at a
  have geod (t) (ht:t∈Icc (0:ℝ) 1):HasGeodesicEquationAt g u t:=by
    have d:=dom _ (i t ht)
    rw [map_smul] at d
    simpa only [u,framedExpMap_apply,map_smul] using hasGeodesicEquationAt_expMap_smul g p (normalFrame g p z) d
  have acc (t) (ht:t∈Icc (0:ℝ) 1):‖deriv (deriv Z) t‖≤C*‖z‖^2:=by
    have h:=actual_minimal_geodesic_ambient_acceleration_bound g Y smooth isometric u t ((ds t ht).of_le (by simp)) (geod t ht) (regular _) (minimal _)
    change ‖deriv (deriv Z) t‖≤ surfaceCurvatureScale Y (u t)*‖deriv Z t‖^2 at h
    rw [speed t ht] at h
    apply h.trans (mul_le_mul_of_nonneg_right (curv _ ?_) (sq_nonneg _))
    exact (distbd t ht).trans (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (norm_nonneg z) ht.2))
  refine ⟨?_,fun t ht=>⟨distbd t ht,speed t ht,physical_curve_velocity_and_chord_errors sz acc t ht⟩⟩
  simp only [u,zero_smul,framedExpMap_apply,map_zero,expMap_zero]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.actual_radial_exponential_step_with_curvature_control
