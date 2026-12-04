import TwoAxisHelicoid.PaperSpinDivisorAtlasSections
import TwoAxisHelicoid.PaperGeneralSurfaceSpinWinding

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Function Bundle
open scoped Topology Manifold ContDiff
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

def spinScalarDirection (w : C(unitInterval,ℂ)) (nz : ∀ t,w t≠0) : C(unitInterval,Circle) :=
  ⟨fun t=>unitComplexDirection (w t) (nz t),unitComplexDirection_continuous w.continuous nz⟩

theorem spinScalarDirection_closed (w : C(unitInterval,ℂ)) (nz : ∀ t,w t≠0) (hw : w 1=w 0) :
    spinScalarDirection w nz 1=spinScalarDirection w nz 0 := by
  apply Subtype.ext
  change w 1/(‖w 1‖:ℂ)=w 0/(‖w 0‖:ℂ)
  rw [hw]

/-- Evaluate the original spin winding using the actual value of a
squared continuous line frame on the velocity of the loop. -/
theorem spinFrame_velocity_winding
    (E : Y → Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
    [∀ b,Module ℝ (E b)] [∀ b,IsScalarTower ℝ ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E→SurfaceCotangentTotal (Y:=Y)) (sq : IsSurfaceSpinSquare E μ)
    (u : C(OrientationCircle,Y)) (smooth : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) 1 (fun t:ℝ=>u (t:OrientationCircle)))
    (regular : ∀ t,surfaceCurveVelocity u t≠0)
    (G : C(unitInterval,Bundle.TotalSpace ℂ E)) (fiber : ∀ t,(G t).1=u (t.1:OrientationCircle))
    (period : G 1=G 0) (w : C(unitInterval,ℂ)) (nz : ∀ t,w t≠0) (hw : w 1=w 0)
    (read : ∀ t,(show ℂ →L[ℂ] ℂ from (μ (G t)).2) (surfaceCurveVelocity u t.1)=w t) :
    surfaceCurveSpinValue E μ sq u smooth regular =
      (circleLoopWinding (spinScalarDirection w nz) (spinScalarDirection_closed w nz hw) : ZMod 2)+1 := by
  let velocity := surfaceCurveVelocityField u smooth
  let inv : C(unitInterval,ℂ) := ⟨fun t=>(w t)⁻¹,w.continuous.inv₀ nz⟩
  let V : C(unitInterval,TangentBundle 𝓘(ℂ) Y) :=
    ⟨fun t=>⟨(velocity t).1,inv t*(show ℂ from (velocity t).2)⟩,complex_smul_tangentBundle_continuous inv velocity⟩
  have base (t) : (V t).1=u (t.1:OrientationCircle) := rfl
  have vn (t) : (show ℂ from (V t).2)≠0 := mul_ne_zero (inv_ne_zero (nz t)) (regular t.1)
  have closed : V 1=V 0 := by
    change (⟨(velocity 1).1,(w 1)⁻¹*(show ℂ from (velocity 1).2)⟩ : TangentBundle 𝓘(ℂ) Y)=
      ⟨(velocity 0).1,(w 0)⁻¹*(show ℂ from (velocity 0).2)⟩
    rw [hw,show velocity 1=velocity 0 from surfaceCurveVelocityField_closed u smooth]
  have lifting : HasSurfaceClosedSpinLift E μ u V := by
    refine ⟨G,fiber,period,fun t=>⟨1,zero_lt_one,?_⟩⟩
    change (show ℂ →L[ℂ] ℂ from (μ (G t)).2) ((w t)⁻¹ • surfaceCurveVelocity u t.1)=_
    rw [map_smul,read,smul_eq_mul,inv_mul_cancel₀ (nz t)]
    norm_num
  rw [(paper_definition_8_1_part_4_general_surface_curve E μ sq u smooth regular).2 V base closed vn lifting]
  have eq : surfaceCurveTangentRatio u smooth regular V base vn=spinScalarDirection w nz := by
    ext t
    have ratio : surfaceCurveVelocity u t.1/((w t)⁻¹*surfaceCurveVelocity u t.1)=w t := by
      field_simp [regular t.1,nz t]
    change (surfaceCurveVelocity u t.1/((w t)⁻¹*surfaceCurveVelocity u t.1))/(‖surfaceCurveVelocity u t.1/((w t)⁻¹*surfaceCurveVelocity u t.1)‖:ℂ)=w t/(‖w t‖:ℂ)
    rw [ratio]
  simp only [eq]

namespace SpinDivisorCanonicalForms
variable {O : SpinDivisorOverlap Y} (K : SpinDivisorCanonicalForms O)

/-- The original divisor spin has a continuous unit spin frame on the
entire unmarked locus and its square is exactly the regular differential. -/
theorem regular_frame {T : Type*} [TopologicalSpace T] (p : C(T,Y)) (away : ∀ t,p t∈O.U) :
    ∃ G : C(T,TotalSpace ℂ O.Line),∀ t,(G t).1=p t ∧
      (show ℂ →L[ℂ] ℂ from (K.square (G t)).2)=K.form false (p t) := by
  classical
  let s (x : Y) : O.Line x := (1:ℂ)
  have coord (x : Y) (hx : x∈O.U) : O.readSection false s x=1 := by
    change O.multiplier (if x∈O.U then false else true) false x * 1=1
    simp [hx,SpinDivisorOverlap.multiplier]
  have cont (x : Y) (hx : x∈O.U) : ContinuousAt (fun z=>(⟨z,s z⟩ : TotalSpace ℂ O.Line)) x := by
    apply ContMDiffAt.continuousAt (I:=𝓘(ℂ)) (I':=𝓘(ℂ).prod 𝓘(ℂ)) (n:=ω)
    apply (O.readSection_holomorphic_iff false hx s).mpr
    apply (contMDiffAt_const (c:=(1:ℂ))).congr_of_eventuallyEq
    filter_upwards [O.openU.mem_nhds hx] with z hz
    exact coord z hz
  refine ⟨⟨fun t=>⟨p t,s (p t)⟩,continuous_iff_continuousAt.mpr (fun t=>(cont _ (away t)).comp p.continuous.continuousAt)⟩,?_⟩
  intro t
  refine ⟨rfl,?_⟩
  change K.squareFiber (p t) (s (p t))=_
  rw [K.in_coordinates false (p t) (away t)]
  change (O.readSection false s (p t))^2 • K.form false (p t)=_
  rw [coord _ (away t),one_pow,one_smul]

end SpinDivisorCanonicalForms
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinFrame_velocity_winding
#print axioms TwoAxisHelicoid.Paper.SpinDivisorCanonicalForms.regular_frame
