import TwoAxisHelicoid.PaperSpinRegularSegmentClosing
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric Function Bundle Manifold CategoryTheory
open scoped Topology ContDiff Manifold
variable {Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

omit [IsManifold 𝓘(ℂ) ω Y] in
theorem spin_tangent_unit_factor (w:SurfaceNonzeroTangent Y):scaleNonzeroTangent 1 one_ne_zero w=w:=by
  apply Subtype.ext
  refine Bundle.TotalSpace.ext (show w.val.1=w.val.1 from rfl) ?_
  apply heq_of_eq
  change ((1:ℝ):ℂ) • w.val.2=w.val.2
  simp

namespace SpinSmoothSegment
def tangentOn (P:SpinSmoothSegment Y):C(Icc (0:ℝ) P.duration,SurfaceNonzeroTangent Y) := by
  let f (t:Icc (0:ℝ) P.duration):=smoothCurveGermTangent P.path t.val (P.regular _ t.property)
  refine ⟨f,Continuous.subtype_mk ?_ _⟩
  apply continuous_iff_continuousAt.mpr
  intro t
  rw [FiberBundle.continuousAt_totalSpace]
  have st:=P.regular t.val t.property
  have cont:=st.smooth.continuousAt.comp (continuous_subtype_val.continuousAt (x:=t))
  refine ⟨cont,?_⟩
  let y:=P.path t.val
  let c:=chartAt ℂ y
  have chart:ContDiffAt ℝ ∞ (c ∘ P.path) t.val:=(contMDiffAt_iff_target.mp st.smooth).2.contDiffAt
  have vel:ContinuousAt (deriv (c ∘ P.path)) t.val:=
    (chart.fderiv_right (m:=0) (by simp)).continuousAt.clm_apply (continuousAt_const (y:=(1:ℝ)))
  apply (vel.comp (continuous_subtype_val.continuousAt (x:=t))).congr_of_eventuallyEq
  filter_upwards [cont (c.open_source.mem_nhds (mem_chart_source ℂ y))] with s hs
  exact actual_curve_germ_tangent_chart (P.regular s.val s.property) y hs

def tangentExtension (P:SpinSmoothSegment Y):C(ℝ,SurfaceNonzeroTangent Y):=
  P.tangentOn.comp ⟨fun t=>⟨max 0 (min P.duration t),le_max_left ..,max_le P.positive.le (min_le_left ..)⟩,
    (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _⟩

theorem tangent_on_interval (P:SpinSmoothSegment Y) (t:ℝ) (ht:t∈Icc 0 P.duration) :
    P.tangentExtension t=smoothCurveGermTangent P.path t (P.regular t ht) :=by
  have eq:max 0 (min P.duration t)=t:=by rw [min_eq_right ht.2,max_eq_right ht.1]
  let x:Icc (0:ℝ) P.duration:=⟨max 0 (min P.duration t),le_max_left ..,max_le P.positive.le (min_le_left ..)⟩
  exact congrArg P.tangentOn (show x=⟨t,ht⟩ from Subtype.ext eq)

def tangentEdge (P:SpinSmoothSegment Y):(geometricSingularComplex (SurfaceNonzeroTangent Y)).opcycles 1:=
  affineCurveEdge P.tangentExtension 0 P.duration

theorem closed_tangent_edge {P:SpinSmoothSegment Y} (u:RegularSpinCurve Y) (sm:ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter u.map))
    (ag:∀t∈Icc (0:ℝ) 1,u.map (t:OrientationCircle)=P.path (P.duration*t)):
    (geometricSingularComplex (SurfaceNonzeroTangent Y)).homologyι 1 u.tangentClass=P.tangentEdge := by
  let T:=P.duration
  have tp:0<T:=P.positive
  let U:=circleRealParameter u.map
  let reg (t:ℝ):SmoothRegularSurfaceGerm U t:=⟨sm t,u.regular t⟩
  rw [genuineTangentClass_scaled_edge u sm T⁻¹ (inv_pos.mpr tp)]
  apply generalPathEdgeClass_congr_points
  intro t
  rw [affineCurveSegment_apply,affineCurveSegment_apply]
  simp only [mul_zero,zero_add,mul_one]
  have ht:T*t.val∈Icc 0 T:=⟨mul_nonneg tp.le t.2.1,mul_le_of_le_one_right tp.le t.2.2⟩
  rw [show t.val*P.duration=T*t.val by ring,P.tangent_on_interval _ ht]
  let r (x:ℝ):=T*x
  have d:HasDerivAt r T t.val:=by
    have h:=(hasDerivAt_id' t.val).const_mul T
    rw [mul_one] at h;exact h
  have shift:=scaled_germ_tangent_of_affine_agreement (f:=U) (g:=P.path) (show (0:ℝ)<1 by norm_num)
    t.property r T T⁻¹ 1 (inv_mul_cancel₀ tp.ne') (inv_ne_zero tp.ne') one_ne_zero d (reg t.val) (P.regular _ ht) (fun x hx=>ag x hx)
  exact shift.trans (spin_tangent_unit_factor _)
end SpinSmoothSegment
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinSmoothSegment.closed_tangent_edge
