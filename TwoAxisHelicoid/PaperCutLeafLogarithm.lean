import TwoAxisHelicoid.PaperSpatialTurnAngle
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.SeparatedMap

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Complex Metric
open scoped Topology RealInnerProductSpace

/-- A straightened normal axis supplies an ordinary global complex
logarithm of the physical planar projection on its complement. -/
theorem cut_leaf_projection_has_complex_logarithm
    (X:ℂ→E3)(emb:Topology.IsEmbedding X)(m:E3)
    (axis:∀z:ℂ,X z∈range (fun t:ℝ=>t • m) ↔ z.im=0)
    (P:E3→ℂ)(cp:Continuous P)(ker:∀v,P v=0 ↔ v∈range (fun t:ℝ=>t • m)):
    ∃L:E3→ℂ,ContinuousOn L {v:E3|v∈range X ∧ P v≠0} ∧
      ∀v,v∈range X→P v≠0→Complex.exp (L v)=P v:=by
  obtain ⟨a,ca,ph⟩:=cut_leaf_ambient_angle X emb m axis P cp ker
  let L(v:E3):ℂ:=(Real.log ‖P v‖:ℝ)+((2*Real.pi*a v:ℝ):ℂ)*I
  have cr:ContinuousOn (fun v:E3=>Real.log ‖P v‖) {v:E3|v∈range X ∧ P v≠0}:=
    cp.norm.continuousOn.log (fun _ hv=>norm_ne_zero_iff.mpr hv.2)
  refine ⟨L,(continuous_ofReal.comp_continuousOn cr).add
    ((continuous_ofReal.comp_continuousOn (continuousOn_const.mul ca)).mul continuousOn_const),?_⟩
  intro v hv pn
  have c:orientationRay ((a v:ℝ):OrientationCircle)=Complex.exp (((2*Real.pi*a v:ℝ):ℂ)*I):=by
    simp only [orientationRay,orientationCircleHomeomorph,AddCircle.homeomorphCircle_apply,
      AddCircle.toCircle_apply_mk,div_one,Circle.coe_exp]
  change Complex.exp (((Real.log ‖P v‖:ℝ):ℂ)+((2*Real.pi*a v:ℝ):ℂ)*I)=P v
  rw [Complex.exp_add,←Complex.ofReal_exp,Real.exp_log (norm_pos_iff.mpr pn),←c,ph v hv pn]
  exact planeOrientationDirection_reconstruct pn

private theorem complex_exp_local_injectivity : IsLocallyInjective Complex.exp:=by
  intro x
  let U:={z:ℂ| -Real.pi<(z-x).im ∧ (z-x).im<Real.pi}
  have co:Continuous (fun z:ℂ=>(z-x).im):=continuous_im.comp (continuous_id.sub continuous_const)
  refine ⟨U,(isOpen_lt continuous_const co).inter (isOpen_lt co continuous_const),?_,?_⟩
  · simp [U,Real.pi_pos]
  · intro z hz w hw h
    have e:Complex.exp (z-x)=Complex.exp (w-x):=by simp only [Complex.exp_sub,h]
    exact sub_left_inj.mp (Complex.exp_inj_of_neg_pi_lt_of_le_pi hz.1 hz.2.le hw.1 hw.2.le e)

/-- Any connected exponential disk in the domain of an ambient
logarithm has a single-valued inverse there and hence is embedded if its
parameter domain is compact. No differentiability assumption is needed. -/
theorem log_section_exact_continuous_inverse {M:Type*}[TopologicalSpace M]
    {D:Set M} (L:M→ℂ)(cl:ContinuousOn L D)(P:M→ℂ)(logarithm:∀v∈D,Complex.exp (L v)=P v)
    {R:ℝ}(rp:0<R)(F:C(closedBall (0:ℂ) R,M))(inside:∀z,F z∈D)
    (project:∀z,P (F z)=Complex.exp z*P (F ⟨0,mem_closedBall_self rp.le⟩)):
    ∀z,L (F z)=z+L (F ⟨0,mem_closedBall_self rp.le⟩):=by
  let K:=closedBall (0:ℂ) R
  let _:PreconnectedSpace K:=isPreconnected_iff_preconnectedSpace.mp (convex_closedBall (0:ℂ) R).isPreconnected
  let o:K:=⟨0,mem_closedBall_self rp.le⟩
  have eq:(fun z:K=>L (F z))=fun z:K=>(z:ℂ)+L (F o):=
    (T2Space.isSeparatedMap Complex.exp).eq_of_comp_eq complex_exp_local_injectivity
      (cl.comp_continuous F.continuous inside) (continuous_subtype_val.add continuous_const) (by
        funext z;change Complex.exp (L (F z))=Complex.exp ((z:ℂ)+L (F o))
        rw [logarithm _ (inside z),project,Complex.exp_add,logarithm _ (inside o)]) o (by simp [o])
  exact congrFun eq
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.cut_leaf_projection_has_complex_logarithm
#print axioms TwoAxisHelicoid.Paper.log_section_exact_continuous_inverse
