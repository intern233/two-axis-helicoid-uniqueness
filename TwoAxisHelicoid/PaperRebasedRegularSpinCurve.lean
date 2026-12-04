import TwoAxisHelicoid.PaperActualSelfCrossingSpinCorrection

/-! Move any prescribed parameter to the base of a circle without changing its
actual tangent homology class, physical spin, or multiple-image set. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set CategoryTheory
open scoped Topology ContDiff Manifold
variable {Y : Type} [TopologicalSpace Y]

def spinRotatedMap (u : C(OrientationCircle,Y)) (a : ℝ) : C(OrientationCircle,Y) :=
  ⟨fun x=>u (x+(a:OrientationCircle)),u.continuous.comp (continuous_id.add continuous_const)⟩

theorem spinRotatedMap_parameter (u : C(OrientationCircle,Y)) (a t : ℝ) :
    circleRealParameter (spinRotatedMap u a) t = circleRealParameter u (t+a) := by
  change u ((t:OrientationCircle)+(a:OrientationCircle))=u ((t+a:ℝ):OrientationCircle)
  rw [AddCircle.coe_add]

theorem spinRotatedMap_deriv (u : C(OrientationCircle,Y)) (a t : ℝ) (c : Y→ℂ) :
    deriv (c ∘ circleRealParameter (spinRotatedMap u a)) t = deriv (c ∘ circleRealParameter u) (t+a) := by
  have eq : c ∘ circleRealParameter (spinRotatedMap u a) = fun s=> (c ∘ circleRealParameter u) (s+a) :=
    funext (fun s=>congrArg c (spinRotatedMap_parameter u a s))
  rw [eq,deriv_comp_add_const]

variable [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

omit [IsManifold 𝓘(ℂ) ω Y] in
theorem spinRotatedMap_smooth {u : C(OrientationCircle,Y)}
    (smooth : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter u)) (a : ℝ) :
    ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter (spinRotatedMap u a)) := by
  have h := smooth.comp ((contDiff_id.add contDiff_const : ContDiff ℝ ∞ (fun t : ℝ=>t+a)).contMDiff)
  exact h.congr (fun s=>spinRotatedMap_parameter u a s)

def spinRotatedRegular (u : RegularSpinCurve Y)
    (smooth : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter u.map)) (a : ℝ) : RegularSpinCurve Y where
  map := spinRotatedMap u.map a
  smooth := (spinRotatedMap_smooth smooth a).of_le (by simp)
  regular t := by
    change deriv (chartAt ℂ (circleRealParameter (spinRotatedMap u.map a) t) ∘ circleRealParameter (spinRotatedMap u.map a)) t ≠ 0
    rw [spinRotatedMap_parameter,spinRotatedMap_deriv]
    exact u.regular (t+a)

theorem spinRotatedRegular_tangentClass (u : RegularSpinCurve Y)
    (smooth : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter u.map)) (a : ℝ) :
    (spinRotatedRegular u smooth a).tangentClass = u.tangentClass := by
  let w := spinRotatedRegular u smooth a
  let f := circleRealParameter u.map
  let g := circleRealParameter w.map
  have sg : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ g := spinRotatedMap_smooth smooth a
  let rf := fun t=> (⟨smooth t,u.regular t⟩ : SmoothRegularSurfaceGerm f t)
  let rg := fun t=> (⟨sg t,w.regular t⟩ : SmoothRegularSurfaceGerm g t)
  let F := scaledCurveRealTangent 1 one_ne_zero f rf
  let G := scaledCurveRealTangent 1 one_ne_zero g rg
  have point (t : ℝ) : G t=F (t+a) := by
    apply scaled_germ_tangent_of_affine_agreement
      (low:=t-1) (hi:=t+1) (by linarith) ⟨by linarith,by linarith⟩
      (fun s : ℝ=>s+a) 1 1 1 (by norm_num) one_ne_zero one_ne_zero
      ((hasDerivAt_id t).add_const a) (rg t) (rf (t+a))
    exact fun s _=>spinRotatedMap_parameter u.map a s
  have per : Function.Periodic F 1 := scaledRealCircleTangent_periodic u.map rf _ one_ne_zero
  apply (ModuleCat.mono_iff_injective ((geometricSingularComplex (SurfaceNonzeroTangent Y)).homologyι 1)).mp inferInstance
  rw [genuineTangentClass_scaled_edge w sg 1 one_pos,genuineTangentClass_scaled_edge u smooth 1 one_pos]
  change affineCurveEdge G 0 1=affineCurveEdge F 0 1
  calc
    affineCurveEdge G 0 1 = affineCurveEdge F a (a+1) := by
      apply generalPathEdgeClass_congr_points
      intro t
      rw [affineCurveSegment_apply,affineCurveSegment_apply,point]
      apply congrArg F
      ring
    _ = affineCurveEdge F 0 1 := by
      rw [affineCurveEdge_periodic_cut F per a a,←affineCurveEdge_join]

theorem positive_time_between_circle_parameters {a b : OrientationCircle} (ne : a≠b) :
    ∃ s : ℝ,s ∈ Ioo (0:ℝ) 1 ∧ (s:OrientationCircle)+a=b := by
  let t := AddCircle.equivIco (1:ℝ) 0 (b-a)
  have eq : (t.val:OrientationCircle)=b-a := AddCircle.coe_equivIco
  have low : 0<t.val := lt_of_le_of_ne t.property.1 (by
    intro h
    have z : b-a=0 := by rw [←eq,←h,AddCircle.coe_zero]
    exact ne (sub_eq_zero.mp z).symm)
  exact ⟨t.val,⟨low,by simpa using t.property.2⟩,by rw [eq,sub_add_cancel]⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinRotatedRegular_tangentClass
