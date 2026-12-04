import TwoAxisHelicoid.PaperPhysicalTangentVelocityFrames
import TwoAxisHelicoid.PaperTrackingPhysicalGeodesicSteps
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

/-- A finite exponential step can be restarted in its actual final tangent
frame with no change to the length of the step vector. -/
theorem actual_geodesic_step_between_physical_frames
    (g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (Y:M→Fin 3→ℝ)
    (smooth:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3→ℝ) ∞ Y)
    (isometric:∀ p v w,inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w)=g.inner p v w)
    (regular:∀ q,RegularImmersionChart Y (chartAt ℂ q))
    (minimal:∀ q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    (p:M) {R C:ℝ} (compact:IsCompact {q|riemannianEDistOf g p q≤ENNReal.ofReal R})
    (z:ℂ) (inside:‖z‖<R)
    (curv:∀ q,riemannianEDistOf g p q≤ENNReal.ofReal ‖z‖ → surfaceCurvatureScale Y q≤C) :
    let P:=coordinateToEuclidean ∘ Y
    let F:=physicalTangentFrame g P isometric
    ∃ (q:M) (w:ℂ),‖w‖=‖z‖ ∧ riemannianEDistOf g p q≤ENNReal.ofReal ‖z‖ ∧
      ‖F q w-F p z‖≤C*‖z‖^2 ∧ ‖P q-(P p+F p z)‖≤C*‖z‖^2 := by
  let _:NeZero (Module.finrank ℝ ℂ):=⟨ne_of_gt Module.finrank_pos⟩
  intro P F
  let u:=fun t:ℝ=>framedExpMap g p (t • z)
  let q:=u 1
  let w:ℂ:=(normalFrame g q).symm (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) u 1 1)
  have sp:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) ∞ P:=coordinateToEuclidean.contDiff.contMDiff.comp smooth
  have dom:normalFrame g p ((1:ℝ) • z)∈expDomain g p:=
    framed_exp_domain_of_compact_distance_ball g p compact (by simpa only [one_smul,mem_ball_zero_iff] using inside)
  have su:MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) u 1:=
    ((contMDiffAt_framedExpMap g p dom).comp (f:=fun t:ℝ=>t • z) 1
      (show ContDiffAt ℝ ∞ (fun t:ℝ=>t • z) 1 from contDiffAt_id.smul contDiffAt_const).contMDiffAt).mdifferentiableAt (by simp)
  have vel:F q w=deriv (P ∘ u) 1:=physical_curve_velocity_in_frame g P sp isometric u su
  have ini:deriv (P ∘ u) 0=F p z:=physical_exponential_initial_velocity g P sp isometric p z
  obtain ⟨zero,all⟩:=actual_radial_exponential_step_with_curvature_control g Y smooth isometric regular minimal p compact z inside curv
  change u 0=p at zero
  obtain ⟨dst,spd,dv,dx⟩:=all 1 ⟨zero_le_one,le_rfl⟩
  change ‖deriv (P ∘ u) 1‖=‖z‖ at spd
  refine ⟨q,w,((F q).norm_map w).symm.trans ((congrArg norm vel).trans spd),?_,?_,?_⟩
  · simpa only [one_mul] using dst
  · change ‖deriv (P ∘ u) 1-deriv (P ∘ u) 0‖≤C*‖z‖^2*1 at dv
    simpa only [←vel,ini,mul_one] using dv
  · change ‖P q-(P (u 0)+(1:ℝ) • deriv (P ∘ u) 0)‖≤C*‖z‖^2*1 at dx
    simpa only [zero,ini,one_smul,mul_one] using dx

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.actual_geodesic_step_between_physical_frames
