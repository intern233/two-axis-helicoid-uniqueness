import TwoAxisHelicoid.PaperSpinMarkedRootTransfer
import TwoAxisHelicoid.PaperSpinMarkedPullbackSquare
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Bundle Filter Complex Manifold
open scoped Topology Manifold ContDiff Bundle SpinMarked
variable {Y Z:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    [TopologicalSpace Z] [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) ω Z]
variable (f:ContMDiffMap 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Y Z ∞)
variable (E:Z→Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
    [∀ b,Module ℝ (E b)] [∀ b,IsScalarTower ℝ ℂ (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]

namespace SpinMarked
scoped instance pullbackScalarTower : ∀ y,IsScalarTower ℝ ℂ ((f *ᵖ E) y) := fun y=>inferInstanceAs (IsScalarTower ℝ ℂ (E (f y)))
end SpinMarked
open scoped SpinMarked

theorem spinMark_root_eval (L:ℂ→L[ℝ]ℂ) (η:ℂ→L[ℂ]ℂ) (v:ℂ) (a:η (spinMarkDz L*v)=1) :
    η (L v)=spinMarkRatio L v := by
  rw [spinMark_line_scalar] at a
  have nz:spinMarkDz L*v≠0 := by intro h;rw [h,mul_zero] at a;exact zero_ne_one a
  rw [spinMarkRatio,eq_div_iff nz,spinMark_line_scalar]
  linear_combination (norm:=ring) (L v)*a

theorem spinMarked_curve_value_natural (oriented:∀ y,0<LinearMap.det (spinMarkDerivative f y).toLinearMap)
    (μ:Bundle.TotalSpace ℂ E→SurfaceCotangentTotal (Y:=Z)) (sq:IsSurfaceSpinSquare E μ)
    (u:C(OrientationCircle,Y)) (sm:ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) 1 (circleRealParameter u))
    (reg:∀ t,surfaceCurveVelocity u t≠0) :
    let v:=(⟨f,f.contMDiff.continuous⟩:C(Y,Z)).comp u
    ∃ (sv:ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) 1 (circleRealParameter v)) (rv:∀ t,surfaceCurveVelocity v t≠0),
      surfaceCurveSpinValue (f *ᵖ E) (spinMarkedPullbackSquare f E μ) (spinMarkedPullback_is_square f E oriented μ sq) u sm reg =
        surfaceCurveSpinValue E μ sq v sv rv := by
  let v:=(⟨f,f.contMDiff.continuous⟩:C(Y,Z)).comp u
  have sv:ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) 1 (circleRealParameter v):=(f.contMDiff.of_le (by simp)).comp sm
  have chain:=spinMarked_velocity_chain f u sm
  have rv (t:ℝ) : surfaceCurveVelocity v t≠0 := by
    change surfaceCurveVelocity ((⟨f,f.contMDiff.continuous⟩:C(Y,Z)).comp u) t≠0
    rw [chain]
    exact (spinMark_positive_unit ((spinMark_positive_det_iff _).mp (oriented _)) (reg t)).2.1
  refine ⟨sv,rv,?_⟩
  let pull:=spinMarkedPullbackSquare f E μ
  let square:=spinMarkedPullback_is_square f E oriented μ sq
  obtain ⟨g,hg,one⟩:=surfaceCurve_exists_velocity_spin_root (f *ᵖ E) pull square u sm reg
  obtain ⟨c,nz,closed,norm⟩:=spinMark_curve_normalizer f oriented u sm reg
  let push:C(unitInterval,Bundle.TotalSpace ℂ E):=⟨fun s=>spinMarkedPush f E (g s),
    (spinMarkedPullback_projection_smooth f E).continuous.comp g.continuous⟩
  let h:C(unitInterval,Bundle.TotalSpace ℂ E):=⟨fun s=>spinBundleScale E (c s) (push s),spinBundleScale_curve_continuous E c push⟩
  have base (s:unitInterval) : (h s).1=v (s.val:OrientationCircle):=congrArg f (hg s)
  have eval (s:unitInterval) : (show ℂ→L[ℂ]ℂ from (μ (h s)).2) (surfaceCurveVelocity v s.val)=1 := by
    let y:=u (s.val:OrientationCircle)
    let η:ℂ→L[ℂ]ℂ:=(μ (push s)).2
    let w:=surfaceCurveVelocity u s.val
    have raw:=one s
    change η (spinMarkDz (spinMarkDerivative f (g s).1)*w)=1 at raw
    rw [hg s] at raw
    have val:=spinMark_root_eval (spinMarkDerivative f y) η w raw
    have hom:=sq.2.1 (push s).1 (c s) (push s).2
    change (show ℂ→L[ℂ]ℂ from (μ (h s)).2)=(c s)^2 • η at hom
    rw [hom]
    change (c s)^2*η (surfaceCurveVelocity v s.val)=1
    rw [show surfaceCurveVelocity v s.val=spinMarkDerivative f y w from chain s.val,val]
    exact norm s
  rw [surfaceCurveSpinValue_eq_velocity_root_monodromy _ _ square u sm reg g hg one,
    surfaceCurveSpinValue_eq_velocity_root_monodromy E μ sq v sv rv h base eval]
  have gp : (g 1).1=(g 0).1 := by rw [hg,hg];simp [AddCircle.coe_period]
  have back : h 1=h 0 ↔ g 1=g 0 := by
    change spinBundleScale E (c 1) (spinMarkedPush f E (g 1))=spinBundleScale E (c 0) (spinMarkedPush f E (g 0)) ↔ _
    rw [closed,(spinBundleScale_injective E (nz 0)).eq_iff]
    exact ⟨spinMarkedPush_injective_same_base f E gp,congrArg _⟩
  by_cases closedg:g 1=g 0
  · have closedh:=back.mpr closedg
    simp [doubleCoverFiberDiff,closedg,closedh]
  · have openh:=mt back.mp closedg
    simp [doubleCoverFiberDiff,closedg,openh]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinMarked_curve_value_natural
