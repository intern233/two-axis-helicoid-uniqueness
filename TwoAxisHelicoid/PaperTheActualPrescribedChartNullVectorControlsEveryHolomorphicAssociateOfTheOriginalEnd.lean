import TwoAxisHelicoid.PaperEveryPrescribedConnectedOriginalEndChartRealizesOneOrientedPhysicalCompanion
import TwoAxisHelicoid.NullEuclideanMetric
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex Matrix InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- In a prescribed paper chart, holomorphicity and the real position alone
identify the full derivative with the genuine Weierstrass vector. -/
theorem prescribed_original_chart_holomorphic_position_has_true_nonvanishing_null_derivative
    {M:Set E3}(surface:IsEmbeddedMinimalPuncturedTorus M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S)
    (d:OpenPartialHomeomorph M ℂ)(hd:letI:=S;d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)
    {F:ℂ→Fin 3→ℂ}{z:ℂ}(inside:z∈d.target)(an:AnalyticAt ℂ F z)
    (re:∀w:ℂ,coordinateToEuclidean (fun i=>(F w i).re)=(d.symm w:E3)):
    deriv F z=immersionComplexCoefficient ((fun q:M=>(q:E3).ofLp) ∘ d.symm) z ∧ ComplexNull (deriv F z) ∧ deriv F z≠0:=by
  let _:=S
  let _:=hS.1
  let G:=fun q:M=>(q:E3).ofLp
  let X:=G ∘ d.symm
  have ch:∀e∈atlas ℂ M,HarmonicImmersionChart G e:=by
    intro e he w hw
    obtain ⟨reg,harm⟩:=paper_induced_atlas_harmonic surface hS normal.continuous normal.unit e he
    exact ⟨fun b=>(harm w hw).1.comp_CLM (ContinuousLinearMap.proj b),(harm w hw).2,(reg w hw).2⟩
  have geo:=harmonic_immersion_chart_maximal ch hd z inside
  have xd:DifferentiableAt ℝ X z:=(analyticAt_pi_iff.mpr fun i=>_root_.HarmonicAt.analyticAt (geo.1 i)).differentiableAt
  have realPos:(fun w=>coordinateRealPart (F w))=X:=by
    funext w
    exact congrArg WithLp.ofLp (re w)
  have rr:=realPart_primitive_hasFDerivAt an.differentiableAt.hasDerivAt
  rw [realPos] at rr
  have eq:=rr.unique (immersionComplexCoefficient_hasFDerivAt xd)
  have val:deriv F z=immersionComplexCoefficient X z:=by
    funext i
    apply Complex.ext
    · simpa only [nullRealDerivative_apply,one_mul] using congrArg (fun D:ℂ→L[ℝ]RawSpatialCoordinates=>D 1 i) eq
    · have v:=congrArg (fun D:ℂ→L[ℝ]RawSpatialCoordinates=>D I i) eq
      simpa only [nullRealDerivative_apply,mul_re,I_re,I_im,zero_mul,one_mul,zero_sub,neg_inj] using v
  exact ⟨val,val.symm ▸ immersionComplexCoefficient_null geo.2.1,val.symm ▸ immersionComplexCoefficient_regular xd geo.2.2⟩

/-- Any complex phase, and any regular holomorphic change of parameter,
retain the real harmonic and conformal differential used by the actual
Euclidean barrier. -/
theorem real_part_of_any_reparametrized_associate_has_the_actual_conformal_harmonic_differential
    {F:ℂ→Fin 3→ℂ}{J:ℂ→ℂ}{w:ℂ}{c:ℂ}(cn:c≠0)(an:AnalyticAt ℂ F (J w))
    (null:ComplexNull (deriv F (J w)))(reg:deriv F (J w)≠0)(jan:AnalyticAt ℂ J w)(jn:deriv J w≠0):
    let Z:=fun z:ℂ=>coordinateToEuclidean (coordinateRealPart (c • F (J z)))
    HarmonicAt Z w ∧ inner ℝ (fderiv ℝ Z w 1) (fderiv ℝ Z w I)=0 ∧ ‖fderiv ℝ Z w 1‖=‖fderiv ℝ Z w I‖:=by
  intro Z
  let d:=c*deriv J w
  let p:=deriv F (J w)
  let v:=d • p
  have vn:v≠0:=smul_ne_zero (mul_ne_zero cn jn) reg
  have nu:ComplexNull v:=by
    change (d*p 0)^2+(d*p 1)^2+(d*p 2)^2=0
    change (p 0)^2+(p 1)^2+(p 2)^2=0 at null
    linear_combination d^2*null
  have analytic:AnalyticAt ℂ (fun z=>c • F (J z)) w:= (an.comp jan).const_smul (c:=c)
  have hd:HasDerivAt (fun z=>c • F (J z)) v w:=by
    have h:=(an.differentiableAt.hasDerivAt.scomp w jan.differentiableAt.hasDerivAt).const_smul c
    simpa only [v,p,d,mul_smul,Function.comp_def,Pi.smul_apply] using! h
  have dz:=coordinateToEuclidean.hasFDerivAt.comp w (realPart_primitive_hasFDerivAt hd)
  have derivZ:fderiv ℝ Z w=coordinateToEuclidean.comp (nullRealDerivative v):=dz.fderiv
  have harm:HarmonicAt Z w:=(analytic.harmonicAt.comp_CLM coordinateRealPart).comp_CLM coordinateToEuclidean
  obtain ⟨_,_,_,perp⟩:=nullRealDerivative_conformal nu vn
  refine ⟨harm,?_,?_⟩
  · rw [derivZ];change inner ℝ (coordinateToEuclidean (nullRealDerivative v 1)) (coordinateToEuclidean (nullRealDerivative v I))=0
    rw [disk_cartesian_inner];exact perp
  · rw [derivZ]
    change ‖coordinateToEuclidean (nullRealDerivative v 1)‖=‖coordinateToEuclidean (nullRealDerivative v I)‖
    rw [nullRealDerivative_euclidean_norm nu vn,nullRealDerivative_euclidean_norm nu vn,norm_one,norm_I]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.prescribed_original_chart_holomorphic_position_has_true_nonvanishing_null_derivative
#print axioms TwoAxisHelicoid.Paper.real_part_of_any_reparametrized_associate_has_the_actual_conformal_harmonic_differential
