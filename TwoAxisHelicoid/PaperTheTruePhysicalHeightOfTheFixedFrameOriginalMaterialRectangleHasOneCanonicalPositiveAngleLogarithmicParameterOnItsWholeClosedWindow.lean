import TwoAxisHelicoid.PaperEveryFarOriginalUnmarkedSurfaceCarriesOneFixedFrameOrderedEmbeddedMultiturnRectangleOnEveryAnnulusWhereItsActuallySampledCentralPlanesStayCloseToTheInitialFrameWithTrueGaussAndCurvatureControl
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology RealInnerProductSpace
def originalFixedFrameLogDomain(R B:ℝ):Set ℂ:=
  Complex.re ⁻¹' Ioo 0 (Real.log R) ∩ Complex.im ⁻¹' Ioo 0 (2*Real.pi*B)

def originalFixedFrameClosedLogParameters(R B:ℝ)(z:ℂ):Prop:=
  Real.exp z.re∈Icc 1 R ∧ z.im/(2*Real.pi)∈Icc 0 B

/-- Actual material height in positive radians, including both rims and both
seams of the given closed rectangle. -/
def originalFixedFrameLogHeight (s:PaperSurface){R B:ℝ}
    (F:C(Icc (1:ℝ) R × Icc (0:ℝ) B,s.carrier))(a:ℝ)(m:E3)(z:ℂ):ℝ:=by
  classical
  exact if hz:originalFixedFrameClosedLogParameters R B z then
    inner ℝ (a • coordinateToEuclidean (s.position (F (⟨Real.exp z.re,hz.1⟩,⟨z.im/(2*Real.pi),hz.2⟩)))) m else 0

theorem originalFixedFrameLogHeight_at_closed_parameter (s:PaperSurface){R B:ℝ}
    (F:C(Icc (1:ℝ) R × Icc (0:ℝ) B,s.carrier))(a:ℝ)(m:E3){z:ℂ}
    (hz:originalFixedFrameClosedLogParameters R B z):
    originalFixedFrameLogHeight s F a m z=
      inner ℝ (a • coordinateToEuclidean (s.position (F (⟨Real.exp z.re,hz.1⟩,⟨z.im/(2*Real.pi),hz.2⟩)))) m:=by
  classical simp [originalFixedFrameLogHeight,hz]

theorem originalFixedFrameLogDomain_open_convex (R B:ℝ):IsOpen (originalFixedFrameLogDomain R B) ∧ Convex ℝ (originalFixedFrameLogDomain R B):=by
  exact ⟨(isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im),
    ((convex_Ioo (0:ℝ) (Real.log R)).linear_preimage Complex.reCLM.toLinearMap).inter
      ((convex_Ioo (0:ℝ) (2*Real.pi*B)).linear_preimage Complex.imCLM.toLinearMap)⟩

theorem originalFixedFrameLogDomain_subset_closed {R B:ℝ}(rp:0<R){z:ℂ}(hz:z∈originalFixedFrameLogDomain R B):originalFixedFrameClosedLogParameters R B z:=by
  rcases hz with ⟨⟨zl,zr⟩,⟨zb,zt⟩⟩
  change 0<z.re at zl;change z.re<Real.log R at zr
  change 0<z.im at zb;change z.im<2*Real.pi*B at zt
  exact ⟨⟨(Real.one_lt_exp_iff.mpr zl).le,((Real.lt_log_iff_exp_lt rp).mp zr).le⟩,
    ⟨div_nonneg zb.le (by positivity),(div_le_iff₀ (by positivity:0<2*Real.pi)).mpr (by linarith)⟩⟩

theorem originalFixedFrame_polar_of_log (z:ℂ):
    Real.exp z.re • orientationRay ((z.im/(2*Real.pi):ℝ):OrientationCircle)=exp z:=by
  have ray (t:ℝ):orientationRay (t:OrientationCircle)=(Circle.exp (2*Real.pi*t):ℂ):=by
    simp [orientationRay,orientationCircleHomeomorph,AddCircle.homeomorphCircle_apply,AddCircle.toCircle_apply_mk]
  rw [ray,show 2*Real.pi*(z.im/(2*Real.pi))=z.im by field_simp,Complex.real_smul,Circle.coe_exp,Complex.ofReal_exp,←Complex.exp_add]
  exact congrArg exp z.re_add_im

theorem originalFixedFrameLogHeight_is_the_height_of_a_continuous_actual_material_lift
    (s:PaperSurface){R B a:ℝ}(rp:1≤R)(bp:0≤B){m:E3}(unit:‖m‖=1)
    (F:C(Icc (1:ℝ) R × Icc (0:ℝ) B,s.carrier))
    (proj:∀(r:Icc (1:ℝ) R)(t:Icc (0:ℝ) B),
      concentrationPlaneProjection unit (a • coordinateToEuclidean (s.position (F (r,t))))=r.val • orientationRay (t.val:OrientationCircle)):
    ∃f:ℂ→s.carrier,ContinuousOn f (originalFixedFrameLogDomain R B) ∧
      ∀z∈originalFixedFrameLogDomain R B,∃hz:originalFixedFrameClosedLogParameters R B z,
        f z=F (⟨Real.exp z.re,hz.1⟩,⟨z.im/(2*Real.pi),hz.2⟩) ∧
        concentrationPlaneProjection unit (a • coordinateToEuclidean (s.position (f z)))=exp z ∧
        originalFixedFrameLogHeight s F a m z=inner ℝ (a • coordinateToEuclidean (s.position (f z))) m:=by
  classical
  let Ω:=originalFixedFrameLogDomain R B
  have mem (z:ℂ)(hz:z∈Ω):originalFixedFrameClosedLogParameters R B z:=originalFixedFrameLogDomain_subset_closed (by linarith) hz
  let A(z:Ω):Icc (1:ℝ) R:=⟨Real.exp z.val.re,(mem z z.property).1⟩
  let ang (z:Ω):Icc (0:ℝ) B:=⟨z.val.im/(2*Real.pi),(mem z z.property).2⟩
  let o:=F (⟨1,le_rfl,rp⟩,⟨0,le_rfl,bp⟩)
  let f(z:ℂ):s.carrier:=if hz:z∈Ω then F (A ⟨z,hz⟩,ang ⟨z,hz⟩) else o
  have eq (z:ℂ)(hz:z∈Ω):f z=F (A ⟨z,hz⟩,ang ⟨z,hz⟩):=by simp [f,hz]
  have ac:Continuous A:=(Real.continuous_exp.comp (Complex.continuous_re.comp continuous_subtype_val)).subtype_mk _
  have cc:Continuous ang:=((Complex.continuous_im.comp continuous_subtype_val).div_const _).subtype_mk _
  refine ⟨f,continuousOn_iff_continuous_domRestrict.mpr ?_,?_⟩
  · exact (F.continuous.comp (ac.prodMk cc)).congr fun z=>(eq z z.property).symm
  · intro z hz
    refine ⟨mem z hz,eq z hz,?_,?_⟩
    · rw [eq z hz,proj];exact originalFixedFrame_polar_of_log z
    · rw [eq z hz];exact originalFixedFrameLogHeight_at_closed_parameter s F a m (mem z hz)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.originalFixedFrameLogHeight_at_closed_parameter
#print axioms TwoAxisHelicoid.Paper.originalFixedFrameLogDomain_open_convex
#print axioms TwoAxisHelicoid.Paper.originalFixedFrameLogDomain_subset_closed
#print axioms TwoAxisHelicoid.Paper.originalFixedFrame_polar_of_log
#print axioms TwoAxisHelicoid.Paper.originalFixedFrameLogHeight_is_the_height_of_a_continuous_actual_material_lift
