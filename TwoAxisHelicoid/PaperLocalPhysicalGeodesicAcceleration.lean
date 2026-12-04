import TwoAxisHelicoid.PaperPhysicalNormalCurvatureDiagonal
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Submanifold.SecondFundamentalForm.Pointwise
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Topology Metric Manifold Bundle
open scoped Topology ContDiff Manifold RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Riemannian.Geodesic
  DifferentialGeometry.Geometry.Riemannian.AlongCurve DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- The ambient acceleration of any local true geodesic on a minimal immersion
is bounded by the curvature scale times its actual squared speed. -/
theorem actual_minimal_geodesic_ambient_acceleration_bound
    {M:Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    (g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (Y:M→Fin 3→ℝ)
    (smooth:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3→ℝ) ∞ Y)
    (isometric:∀ p v w,inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w)=g.inner p v w)
    (u:ℝ→M) (t:ℝ) (su:ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) 2 u t) (geod:HasGeodesicEquationAt g u t)
    (reg:RegularImmersionChart Y (chartAt ℂ (u t)))
    (mn:coordinateMeanCurvature (Y ∘ (chartAt ℂ (u t)).symm) ((chartAt ℂ (u t)) (u t))=0) :
    let Z:=coordinateToEuclidean ∘ Y ∘ u
    ‖deriv (deriv Z) t‖≤surfaceCurvatureScale Y (u t)*‖deriv Z t‖^2 := by
  let _:NeZero (Module.finrank ℝ ℂ):=⟨ne_of_gt Module.finrank_pos⟩
  let _:NeZero (Module.finrank ℝ SurfaceEuclideanSpace):=⟨ne_of_gt Module.finrank_pos⟩
  intro Z
  let P:=coordinateToEuclidean ∘ Y
  let v:=mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) u t (1:ℝ)
  have sp:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) ∞ P:=coordinateToEuclidean.contDiff.contMDiff.comp smooth
  have sz:ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,SurfaceEuclideanSpace) 2 Z t:=(sp (u t) |>.of_le (by simp)).comp t su
  have cv:covariantAcceleration g u t=0:=by
    obtain ⟨w,b,first,_,second,ode⟩:=geod
    have expr:=covariantAcceleration_modelCoord_of_contMDiffAt g u t su
    change _=deriv (deriv (chartLocalCurve (I:=𝓘(ℝ,ℂ)) u t)) t+chartChristoffelContraction _ _ _ _ _ at expr
    rw [second.deriv,show deriv (chartCurve (I:=𝓘(ℝ,ℂ)) (u t) u) t=w from first.deriv,ode] at expr
    exact (tangentSpaceModelContinuousLinearEquiv (I:=𝓘(ℝ,ℂ)) (u t)).map_eq_zero_iff.mp expr
  have eucl:covariantAcceleration (euclideanMetric (E:=SurfaceEuclideanSpace)) Z t=deriv (deriv Z) t:=by
    have h:=covariantAcceleration_modelCoord_of_contMDiffAt (euclideanMetric (E:=SurfaceEuclideanSpace)) Z t sz
    rw [chartChristoffelContraction_euclideanMetric,add_zero] at h
    exact h
  have ii:=secondFundamentalFormAmbientAt_diagonal_along_curve_of_contMDiffAt g (euclideanMetric (E:=SurfaceEuclideanSpace)) u t
    ((sp (u t)).of_le (by simp)) su
  rw [secondFundamentalFormDiagonalAlongCurve_def,cv,map_zero,sub_zero] at ii
  have same:secondFundamentalFormAmbientAt g (euclideanMetric (E:=SurfaceEuclideanSpace)) P (u t) v v=deriv (deriv Z) t:=ii.trans eucl
  have tangent:mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) P (u t) v=deriv Z t:=by
    have ch:=mvfderiv_comp t ((sp _).mdifferentiableAt (by simp)) (su.mdifferentiableAt (by norm_num))
    rw [mvfderiv_eq_fderiv] at ch
    exact (DFunLike.congr_fun ch (1:ℝ)).symm
  have normG:g.inner (u t) v v=‖deriv Z t‖^2:=by
    have h:=isometric (u t) v v
    have id:=congrArg₂ (fun x y:SurfaceEuclideanSpace=>inner ℝ x y) tangent tangent
    exact h.symm.trans (id.trans (real_inner_self_eq_norm_sq _))
  have b:=minimal_physical_second_form_diagonal_bound g Y smooth isometric (u t) reg mn v
  change (fun y:SurfaceEuclideanSpace=>‖y‖) (secondFundamentalFormAmbientAt g (euclideanMetric (E:=SurfaceEuclideanSpace)) P (u t) v v)≤_ at b
  rw [same,normG] at b
  exact b
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.actual_minimal_geodesic_ambient_acceleration_bound
