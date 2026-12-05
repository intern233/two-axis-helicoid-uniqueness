import TwoAxisHelicoid.PaperFiniteValenceOrFiniteSignedPlanarCoverageOnASingleLevelDetectsMeromorphicExtension
import TwoAxisHelicoid.PaperRawQualitativeLogOrder
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Function Filter Metric Topology
open scoped Topology Manifold ContDiff

/-- On the original properly embedded punctured torus, once its
actual height coefficient has its double pole, a finite signed
planar cover of one level of the *norm* of the actual Gauss map
forces its logarithmic differential to have its required double pole.
Neither a logarithm nor bounded curvature is supplied as input. -/
theorem one_finite_signed_level_cover_of_the_actual_gauss_norm_gives_a_logarithmic_double_pole
    {M:Set E3}(raw:IsEmbeddedMinimalPuncturedTorus M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S):
    letI:=S
    ∀(E:PuncturedComplexEnd M),E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M→
    let Y:=(fun x:M=>WithLp.ofLp (x:E3)) ∘ E.coord.symm
    MeromorphicAt (fun z=>immersionComplexCoefficient Y z 2) 0→
    meromorphicOrderAt (fun z=>immersionComplexCoefficient Y z 2) 0=((-2:ℤ):WithTop ℤ)→
    ∃t>0,∀(c d:ℝ),0<d→∀{ι:Type*}[Finite ι](f:ι→Schoenflies.Plane→ℂ),
    (∀i,IsOpenEmbedding (f i))→(∀i,range (f i)⊆{z:ℂ|0<‖z‖ ∧ ‖z‖<t})→
    (∀i,((connectedComponentIn {p:Schoenflies.Plane | c<Real.log ‖immersionGaussMap Y (f i p)‖}) '' {p | c<Real.log ‖immersionGaussMap Y (f i p)‖}).Finite)→
    (∀i,((connectedComponentIn {p:Schoenflies.Plane | Real.log ‖immersionGaussMap Y (f i p)‖<c}) '' {p | Real.log ‖immersionGaussMap Y (f i p)‖<c}).Finite)→
    (∀z:ℂ,0<‖z‖→‖z‖< min t d→Real.log ‖immersionGaussMap Y z‖=c→∃i,z∈range (f i))→
    MeromorphicAt (immersionGaussLogDerivative Y) 0 ∧
      meromorphicOrderAt (immersionGaussLogDerivative Y) 0=((-2:ℤ):WithTop ℤ):=by
  let _:=S
  let _:=hS.1
  intro E he Y hm ord
  obtain ⟨_,_,_,_,P,measures⟩:=raw_annular_horizontal_chart_data raw normal hS E he
  let H:=P 2
  have hd:deriv H=ᶠ[𝓝[≠] (0:ℂ)] (fun z=>immersionComplexCoefficient Y z 2):=(measures 2).mono fun _ h=>h.2.deriv
  obtain ⟨hmH,_,ho⟩:=meromorphic_primitive_order_of_negative_derivative
    ((measures 2).mono fun _ h=>h.2.differentiableAt) (hm.congr hd.symm)
    ((meromorphicOrderAt_congr hd).trans ord) (by decide)
  have simple:meromorphicOrderAt H 0=((-1:ℤ):WithTop ℤ):=by simpa using ho
  obtain ⟨J,logEq⟩:=raw_unmarked_simple_height_pole_gives_gauss_log raw normal hS E he H hmH simple ((measures 2).mono fun _ h=>h.1)
  obtain ⟨t,tp,localJ⟩:=Metric.mem_nhdsWithin_iff.mp logEq
  have data(z:ℂ)(hz:0<‖z‖ ∧ ‖z‖<t):AnalyticAt ℂ J z ∧ immersionGaussMap Y z=exp (J z):=
    localJ (show z∈ball (0:ℂ) t ∩ {0}ᶜ from ⟨mem_ball_zero_iff.mpr hz.2,norm_pos_iff.mp hz.1⟩)
  have realJ(z:ℂ)(hz:0<‖z‖ ∧ ‖z‖<t):(J z).re=Real.log ‖immersionGaussMap Y z‖:=by
    rw [(data z hz).2,norm_exp,Real.log_exp]
  refine ⟨t,tp,?_⟩
  intro c d dp ι _ f emb into plus minus cover
  have rel(i:ι)(p:Schoenflies.Plane):(J (f i p)).re=Real.log ‖immersionGaussMap Y (f i p)‖:=realJ _ (into i (mem_range_self p))
  have mj:MeromorphicAt J 0:=finite_signed_planar_coverage_of_one_real_level_gives_meromorphic_extension_at_a_puncture
    tp dp J (fun z hz=>(data z hz).1) c f emb into (by simpa only [rel] using plus) (by simpa only [rel] using minus) (by
      intro z zp zt val
      exact cover z zp zt ((realJ z ⟨zp,zt.trans_le (min_le_left _ _)⟩).symm.trans val))
  have eqLog:immersionGaussMap Y=ᶠ[𝓝[≠] (0:ℂ)] (fun z=>exp (J z)):=logEq.mono fun _ h=>h.2
  have dJ:deriv J=ᶠ[𝓝[≠] (0:ℂ)] immersionGaussLogDerivative Y:=by
    filter_upwards [logEq,punctured_germ_eventually_local eqLog] with z pair loc
    unfold immersionGaussLogDerivative
    rw [pair.2,loc.deriv_eq,(pair.1.differentiableAt.hasDerivAt.cexp).deriv]
    field_simp
  have gm:=mj.deriv.congr dJ
  exact ⟨gm,raw_meromorphic_gauss_differential_order_of_height_double_pole raw normal hS E he hm ord gm⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.one_finite_signed_level_cover_of_the_actual_gauss_norm_gives_a_logarithmic_double_pole
