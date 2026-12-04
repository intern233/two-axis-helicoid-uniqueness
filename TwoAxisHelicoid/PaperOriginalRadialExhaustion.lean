import TwoAxisHelicoid.PaperOriginalShellCompactification
import TwoAxisHelicoid.PaperOriginalLogRadiusSmooth
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex Bundle Manifold MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator
open scoped ContDiff Manifold RealInnerProductSpace TwoAxisHelicoid.PlateauOperators
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

theorem PaperSurface.physical_log_radius_exhausts (s:PaperSurface):
    Tendsto s.physicalLogRadius (cocompact s.carrier) atTop:=by
  let X:=coordinateToEuclidean ∘ s.position
  have cl:IsClosedEmbedding X:=surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
  have go:Tendsto X (cocompact s.carrier) (Bornology.cobounded E3):=by
    rw [Metric.cobounded_eq_cocompact];exact (isProperMap_iff_tendsto_cocompact.mp cl.isProperMap).2
  have far:=tendsto_norm_cobounded_atTop.comp go
  apply Real.tendsto_log_atTop.comp
  apply Filter.tendsto_atTop.mpr
  intro b
  filter_upwards [far.eventually_gt_atTop (max b 1)] with p hp
  change b≤1+‖X p‖^2
  change max b 1<‖X p‖ at hp;have h:=lt_of_le_of_lt (le_max_right b 1) hp
  nlinarith [le_max_left b (1:ℝ),sq_nonneg (‖X p‖-1)]

theorem PaperSurface.physical_radius_sq_gradient (s:PaperSurface) (p:s.carrier):
    let X:=coordinateToEuclidean ∘ s.position
    normGradSqFun s.physicalInducedMetric (fun q=>‖X q‖^2) p≤4*‖X p‖^2:=by
  intro X
  let u(q:s.carrier):=‖X q‖^2
  let g:=s.physicalInducedMetric
  let v:=gradFun g u p
  let D:ℂ→L[ℝ]E3:=mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) X p
  have dX:MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) X p:=s.physical_position_smooth_immersion.1.mdifferentiableAt (by simp)
  have d:((mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) u p) v:ℝ)=2*inner ℝ (X p) (D v):=by
    have eq:=((hasStrictFDerivAt_norm_sq (X p)).hasFDerivAt.hasMFDerivAt.comp p dX.hasMFDerivAt).mfderiv
    exact (congrArg (fun L:TangentSpace 𝓘(ℝ,ℂ) p→L[ℝ]TangentSpace 𝓘(ℝ,ℝ) (u p)=>L v) eq).trans (by
      change (2:ℕ) • (inner ℝ (X p) (D v))=2*_;simp [nsmul_eq_mul])
  have m:g.inner p v v=‖D v‖^2:=real_inner_self_eq_norm_sq (D v)
  have a:‖D v‖^2≤2*‖X p‖*‖D v‖:=by
    rw [←m,inner_gradFun,d]
    calc
      _ ≤ 2*(‖X p‖*‖D v‖):=mul_le_mul_of_nonneg_left (real_inner_le_norm (X p) (D v)) (by norm_num)
      _ = _:=by ring
  have speed:‖D v‖≤2*‖X p‖:=by
    by_contra! bad
    have pos:0<‖D v‖:=by linarith [norm_nonneg (X p)]
    nlinarith [mul_pos (sub_pos.mpr bad) pos]
  change g.inner p v v≤_
  rw [m];nlinarith [sq_nonneg (2*‖X p‖-‖D v‖),mul_nonneg (sub_nonneg.mpr speed) (norm_nonneg (D v))]

theorem PaperSurface.physical_log_radius_gradient_bound (s:PaperSurface) (p:s.carrier):
    normGradSqFun s.physicalInducedMetric s.physicalLogRadius p≤4/(1+‖coordinateToEuclidean (s.position p)‖^2):=by
  let X:=coordinateToEuclidean ∘ s.position
  let u(q:s.carrier):=‖X q‖^2
  have up:0≤u p:=sq_nonneg _
  have d:HasDerivAt (fun t:ℝ=>Real.log (1+t)) (1+u p)⁻¹ (u p):=by
    have add:HasDerivAt (fun t:ℝ=>1+t) 1 (u p):=by simpa using (hasDerivAt_id (u p)).const_add 1
    simpa! only [mul_one,comp_def] using (Real.hasDerivAt_log (x:=1+u p) (by linarith)).comp (u p) add
  have du:MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) u p:=
    ((contDiff_norm_sq ℝ).contMDiff.comp s.physical_position_smooth_immersion.1).mdifferentiableAt (by simp)
  have eq:=normGradSq_scalar_comp s.physicalInducedMetric u _ du d
  change normGradSqFun s.physicalInducedMetric ((fun t:ℝ=>Real.log (1+t)) ∘ u) p≤4/(1+u p)
  rw [eq]
  have bound:=s.physical_radius_sq_gradient p
  change normGradSqFun s.physicalInducedMetric u p≤4*u p at bound
  have gp:0<1+u p:=by linarith
  field_simp [gp.ne'];nlinarith
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.PaperSurface.physical_log_radius_gradient_bound
