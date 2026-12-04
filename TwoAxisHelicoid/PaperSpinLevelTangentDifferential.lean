import TwoAxisHelicoid.PaperSpinUnparametrizedMulticurve
import TwoAxisHelicoid.PaperSpinRegularHeightTransport
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Bundle Manifold Complex
open scoped Topology ContDiff Manifold SmoothPlanarSpin
local notation "Rplane" => 𝓘(ℝ,ℂ)
variable {Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

omit [IsManifold 𝓘(ℂ) ω Y] in
theorem spin_physical_curve_velocity (u:SpinEmbeddedCircle Y) (t:ℝ) :
    mfderiv 𝓘(ℝ) Rplane (circleRealParameter u.curve.map) t 1=surfaceCurveVelocity u.curve.map t := by
  let f:=circleRealParameter u.curve.map
  let y:=f t
  let L:ℝ→L[ℝ]ℂ:=(tangentSpaceCastModel Rplane y).toContinuousLinearMap.comp
    ((mfderiv 𝓘(ℝ) Rplane f t).comp (tangentSpaceCastModel 𝓘(ℝ) t).symm.toContinuousLinearMap)
  have md:MDifferentiableAt 𝓘(ℝ) Rplane f t := (u.smooth t).mdifferentiableAt (by simp)
  have fd:HasFDerivWithinAt (chartAt ℂ y ∘ f) L univ t := by
    simpa only [writtenInExtChartAt,extChartAt,OpenPartialHomeomorph.extend_coe,OpenPartialHomeomorph.extend_coe_symm,
      modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,Function.comp_id,Function.id_comp,range_id,L,f,y,chartAt_self_eq,OpenPartialHomeomorph.refl_symm,OpenPartialHomeomorph.refl_apply,id_eq] using md.hasMFDerivAt.2
  exact (hasFDerivWithinAt_univ.mp fd).hasDerivAt.deriv.symm

theorem spin_regular_height_mfderiv_ne_zero {f:Y→ℝ} (sf:ContMDiff Rplane 𝓘(ℝ) ∞ f) {y:Y}
    (regular:spinSurfaceRegularAt f y) : mfderiv Rplane 𝓘(ℝ) f y≠0 := by
  obtain ⟨a,ys,nz⟩:=regular
  let c:=chartAt ℂ a
  have rt:=c.map_source ys
  have cm:= (smoothSurfaceChartInverse_at a rt).mdifferentiableAt (by simp)
  intro zero
  have z:mfderiv Rplane 𝓘(ℝ) f (c.symm (c y))=0 := (c.left_inv ys).symm ▸ zero
  have comp:=mfderiv_comp (c y) (sf.contMDiffAt.mdifferentiableAt (by simp)) cm
  rw [z,ContinuousLinearMap.zero_comp,mfderiv_eq_fderiv] at comp
  exact nz comp

omit [IsManifold 𝓘(ℂ) ω Y] in
theorem spin_constant_level_annihilates_velocity {f:Y→ℝ} (sf:ContMDiff Rplane 𝓘(ℝ) ∞ f)
    (u:SpinEmbeddedCircle Y) {h:ℝ} (level:∀q,f (u.curve.map q)=h) (t:ℝ) :
    mfderiv Rplane 𝓘(ℝ) f (u.curve.map (t:OrientationCircle)) (surfaceCurveVelocity u.curve.map t)=0 := by
  have comp:=mfderiv_comp t (sf.contMDiffAt.mdifferentiableAt (by simp)) ((u.smooth t).mdifferentiableAt (by simp))
  have eq:f ∘ circleRealParameter u.curve.map=fun _=>h := funext (fun x=>level (x:OrientationCircle))
  change mfderiv 𝓘(ℝ) 𝓘(ℝ) (f ∘ circleRealParameter u.curve.map) t=_ at comp
  rw [eq,mfderiv_const] at comp
  rw [←spin_physical_curve_velocity]
  exact (congrArg (fun A:ℝ→L[ℝ]ℝ=>A 1) comp).symm
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_regular_height_mfderiv_ne_zero
#print axioms TwoAxisHelicoid.Paper.spin_constant_level_annihilates_velocity
