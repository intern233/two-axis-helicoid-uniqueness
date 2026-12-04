import TwoAxisHelicoid.PaperPhysicalFiniteExponentialSteps
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Topology Metric Manifold Bundle
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace
variable {M:Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]

/-- Orthonormal tangent coordinates of the actual Euclidean immersion. -/
def physicalTangentFrame (g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (P:M→SurfaceEuclideanSpace)
    (iso:∀ p v w,inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) P p v)
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) P p w)=g.inner p v w) (p:M) : ℂ→ₗᵢ[ℝ]SurfaceEuclideanSpace where
  toLinearMap:=(mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) P p : ℂ→L[ℝ]SurfaceEuclideanSpace).toLinearMap.comp (normalFrame g p).toLinearMap
  norm_map' z:=by
    let w:=normalFrame g p z
    let D:SurfaceEuclideanSpace:=mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) P p w
    change ‖D‖=‖z‖
    have a:inner ℝ D D=inner ℝ z z:=(iso p w w).trans (normalFrame_inner g p z z)
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at a
    nlinarith [norm_nonneg D,norm_nonneg z]

theorem physical_curve_velocity_in_frame
    (g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (P:M→SurfaceEuclideanSpace)
    (sp:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) ∞ P)
    (iso:∀ p v w,inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) P p v)
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) P p w)=g.inner p v w)
    (u:ℝ→M) {t:ℝ} (su:MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) u t) :
    physicalTangentFrame g P iso (u t) ((normalFrame g (u t)).symm (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) u t (1:ℝ)))=deriv (P ∘ u) t := by
  change mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) P (u t) ((normalFrame g (u t)) (_))=_
  rw [ContinuousLinearEquiv.apply_symm_apply]
  have ch:=mvfderiv_comp t ((sp _).mdifferentiableAt (by simp)) su
  rw [mvfderiv_eq_fderiv] at ch
  exact (DFunLike.congr_fun ch (1:ℝ)).symm

theorem physical_exponential_initial_velocity [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)]
    (g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (P:M→SurfaceEuclideanSpace)
    (sp:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) ∞ P)
    (iso:∀ p v w,inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) P p v)
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) P p w)=g.inner p v w) (p:M) (z:ℂ) :
    deriv (fun t:ℝ=>P (framedExpMap g p (t • z))) 0=physicalTangentFrame g P iso p z := by
  let _:NeZero (Module.finrank ℝ ℂ):=⟨ne_of_gt Module.finrank_pos⟩
  have dom:normalFrame g p (0:ℂ)∈expDomain g p:=by rw [map_zero];exact zero_mem_expDomain g p
  have d:(mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (framedExpMap g p) (0:ℂ):ℂ→L[ℝ]ℂ)=(normalFrame g p).toContinuousLinearMap:=by
    rw [mfderiv_framedExpMap g p dom,map_zero]
    change (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (fun w:ℂ=>expMap g p (show TangentSpace 𝓘(ℝ,ℂ) p from w)) (0:ℂ)).comp _=_
    rw [mfderiv_expMap_at_zero]
    rfl
  let L:ℝ→L[ℝ]ℂ:=(ContinuousLinearMap.id ℝ ℝ).smulRight z
  have zero:L 0=0:=L.map_zero
  have orig:framedExpMap g p (0:ℂ)=p:=by rw [framedExpMap_apply,map_zero,expMap_zero]
  have sm:MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (framedExpMap g p) (L 0):=zero ▸ (contMDiffAt_framedExpMap g p dom).mdifferentiableAt (by simp)
  have inner:=mfderiv_comp (f:=(L:ℝ→ℂ)) (g:=framedExpMap g p) 0 sm ((L.contMDiff (n:=(∞:ℕ∞ω))).mdifferentiableAt (by simp))
  have outer:=mvfderiv_comp (f:=framedExpMap g p ∘ (L:ℝ→ℂ)) (g:=P) 0 ((sp _).mdifferentiableAt (by simp)) (sm.comp 0 ((L.contMDiff (n:=(∞:ℕ∞ω))).mdifferentiableAt (by simp)))
  rw [mvfderiv_eq_fderiv,inner,L.mfderiv_eq,zero,d] at outer
  have app:=DFunLike.congr_fun outer (1:ℝ)
  change deriv (fun t:ℝ=>P (framedExpMap g p (t • z))) 0=
    (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) P (framedExpMap g p (L 0)) : ℂ→L[ℝ]SurfaceEuclideanSpace) ((normalFrame g p) (L 1)) at app
  change _=(mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) P p : ℂ→L[ℝ]SurfaceEuclideanSpace) (normalFrame g p z)
  have origin:framedExpMap g p (L 0)=p:=by rw [zero,orig]
  have shift:=congrArg (fun x:M=>(mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) P x : ℂ→L[ℝ]SurfaceEuclideanSpace) (normalFrame g p z)) origin
  exact (by simpa only [show L 1=z by simp [L]] using app : deriv (fun t:ℝ=>P (framedExpMap g p (t • z))) 0=_).trans shift

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.physicalTangentFrame
#print axioms TwoAxisHelicoid.Paper.physical_curve_velocity_in_frame
#print axioms TwoAxisHelicoid.Paper.physical_exponential_initial_velocity
