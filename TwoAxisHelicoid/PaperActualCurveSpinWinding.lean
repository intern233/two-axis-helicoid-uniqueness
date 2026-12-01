import TwoAxisHelicoid.PaperSmoothTorusCurve
import TwoAxisHelicoid.PaperSpinPositiveFieldExistence
import TwoAxisHelicoid.PaperTorusDisjointHomology

/-! The spin winding formula for ANY actual regular C¹ embedded torus
circle. Its smooth planar lift, lattice period, and closed positive spin
lifting field are all constructed; none is an external input. The quadratic
function is evaluated on the original curve's genuine singular-H₁ class. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Topology Bundle
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1800000
variable (L : PeriodPair) (E : PeriodTorus L → Type*)
  [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
variable (μ : Bundle.TotalSpace ℂ E → TorusCotangentTotal L) (hμ : Continuous μ)
  (hbase : ∀ v : Bundle.TotalSpace ℂ E,(μ v).1=v.1)
  (hhom : ∀ (b : PeriodTorus L) (a : ℂ) (v : E b),
    (show ℂ →L[ℂ] ℂ from (μ ⟨b,a • v⟩).2)=a^2 • (show ℂ →L[ℂ] ℂ from (μ ⟨b,v⟩).2))
  (hsurj : Function.Surjective μ)

include hμ hbase hhom hsurj in
 theorem actualSpinQuadratic_original_curve_winding
    (u : C(OrientationCircle,PeriodTorus L)) (embedded : IsEmbedding u)
    (smooth : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) 1 (fun t : ℝ=>u (t:OrientationCircle)))
    (regular : ∀ t : ℝ,deriv (fun r : ℝ=>chartAt ℂ (u (t:OrientationCircle))
      (u (r:OrientationCircle))) t≠0) :
    ∃ (γ : ℝ → ℂ) (ν : L.lattice) (hγ : ContDiff ℝ 1 γ)
      (period : ∀ t,γ (t+1)=γ t+ν.1),
      (∀ t,periodTorusProjection L (γ t)=u (t:OrientationCircle)) ∧
      ∃ (hregular : ∀ t,deriv γ t≠0) (w : C(unitInterval,Circle)) (hw : w 1=w 0),
        HasClosedSpinDirectionLift L E μ
          (periodicPlaneCurveLoop L γ hγ.continuous ν period) w ∧
        actualSpinQuadratic L E μ hμ hbase hhom hsurj (torusCircleHomologyClass L u)=
          (circleLoopWinding (circleLoopQuotient (regularCurveDirection γ hγ hregular) w)
            (circleLoopQuotient_closed _ w (regularCurveDirection_closed hγ period hregular) hw):ZMod 2)+1 := by
  obtain ⟨γ,ν,hγ,proj,period,derivative⟩:=smooth_torus_orientation_circle_period L u smooth
  have hregular:∀ t,deriv γ t≠0:=fun t=>by rw [derivative];exact regular t
  obtain ⟨w,hw,positive⟩:=actualSpin_exists_positive_direction L E μ hμ hbase hhom hsurj
    (γ 0) (periodicPlaneCurveLoop L γ hγ.continuous ν period)
  refine ⟨γ,ν,hγ,period,proj,hregular,w,hw,positive,?_⟩
  have hc:torusCircleHomologyClass L u=torusLoopHomologyClass L
      (periodicPlaneCurveLoop L γ hγ.continuous ν period):=
    torusLoopHomologyClass_congr L _ _ (fun s=>(proj s.1).symm)
  rw [hc]
  exact actualSpinQuadratic_winding L E μ hμ hbase hhom hsurj
    γ hγ ν period hregular u embedded proj w hw positive

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.actualSpinQuadratic_original_curve_winding
