import TwoAxisHelicoid.PaperTheExactTransverseConjugateFluxDerivativeOnEveryRadialMaterialGraphHasItsGeometricSheetSign
import TwoAxisHelicoid.TransversePhysicalGraphRegularity
import TwoAxisHelicoid.TubeChartShape
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex Matrix InnerProductSpace
open scoped Matrix Topology RealInnerProductSpace ContDiff Manifold
/-- Continuity of the material section and strict transversality force
the original position and height to be differentiable, with exactly the
physical derivative prescribed by the radial projection. -/
theorem a_continuous_transverse_original_radial_material_graph_has_the_actual_scaled_radial_derivative
    (s:PaperSurface){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    {a:ℝ}(ha:0<a){p:ℂ→s.carrier}{h:ℂ→ℝ}{z:ℂ}(b d m:E3)
    (cp:ContinuousAt p z)(ch:ContinuousAt h z)
    (angle:inner ℝ m (ν (coordinateToEuclidean (s.position (p z))))≠0)
    (proj:∀ᶠ w in 𝓝 z,a • coordinateToEuclidean (s.position (p w))=b+w.re • d+h w • m) :
    DifferentiableAt ℝ (s.position ∘ p) z ∧ DifferentiableAt ℝ h z ∧
    a • coordinateToEuclidean (fderiv ℝ (s.position ∘ p) z 1)=d+fderiv ℝ h z 1 • m := by
  let e:=chartAt ℂ (p z)
  let g:=e ∘ p
  let X:=coordinateToEuclidean ∘ (s.position ∘ e.symm)
  let Y:=fun v:ℂ=>a • X v
  let N:=ν (coordinateToEuclidean (s.position (p z)))
  have src:p z∈e.source:=mem_chart_source ℂ (p z)
  have tgt:g z∈e.target:=e.map_source src
  have back:e.symm (g z)=p z:=e.left_inv src
  have cg:ContinuousAt g z:=(e.continuousAt src).comp cp
  have same:(s.position ∘ e.symm) ∘ g =ᶠ[𝓝 z] s.position ∘ p:=by
    filter_upwards [cp (e.open_source.mem_nhds src)] with w hw
    exact congrArg s.position (e.left_inv hw)
  have reg:=s.regular_charts (p z)
  have raw:HasFDerivAt X (fderiv ℝ X (g z)) (g z):=(tube_chart_position_contDiffAt reg tgt).differentiableAt (by simp) |>.hasFDerivAt
  have scaled:HasFDerivAt Y (a • fderiv ℝ X (g z)) (g z):=raw.const_smul a
  have inj:Injective (fderiv ℝ Y (g z)):=by
    rw [scaled.fderiv]
    intro w v eq
    apply tube_chart_position_injective reg tgt
    change a • fderiv ℝ X (g z) w=a • fderiv ℝ X (g z) v at eq
    exact (smul_right_injective _ ha.ne') eq
  have perp (v:ℂ):inner ℝ (fderiv ℝ Y (g z) v) N=0:=by
    have rawperp:=normal.perpendicular X (g z) _ raw (Eventually.of_forall fun w=>⟨e.symm w,rfl⟩) v
    change inner ℝ _ (ν (coordinateToEuclidean (s.position (e.symm (g z)))))=0 at rawperp
    rw [back] at rawperp
    rw [scaled.fderiv]
    exact (real_inner_smul_left _ _ _).trans (mul_eq_zero_of_right a rawperp)
  have gs:(Y ∘ g)=ᶠ[𝓝 z] fun w:ℂ=>b+w.re • d+h w • m:=by
    filter_upwards [same,proj] with w sw pw
    change a • coordinateToEuclidean ((s.position ∘ e.symm ∘ g) w)=_ 
    exact (congrArg (fun t=>a • coordinateToEuclidean t) sw).trans pw
  let B:=fun w:ℂ=>b+w.re • d
  have dB:HasFDerivAt B (Complex.reCLM.smulRight d) z:=by
    exact (Complex.reCLM.hasFDerivAt.smul_const d).const_add b
  have sB:ContDiffAt ℝ 1 B z:=contDiffAt_const.add (Complex.reCLM.contDiff.contDiffAt.smul contDiffAt_const)
  have unscaled:ContDiffAt ℝ 1 X (g z):=(tube_chart_position_contDiffAt reg tgt).of_le (by simp)
  have sY:ContDiffAt ℝ 1 Y (g z):=(contDiffAt_const (c:=a)).smul unscaled
  obtain ⟨sg,sh,_,_⟩:=continuous_transverse_normal_graph_regular (X:=B) (N:=fun _=>m)
    (Y:=Y) (g:=g) (u:=h) (n:=1) (by decide) sB contDiffAt_const sY inj (m:=N) perp angle ch cg gs
  have dx:DifferentiableAt ℝ (s.position ∘ p) z:=
    (((reg _ tgt).1.differentiableAt (by simp)).comp z (sg.differentiableAt (by decide))).congr_of_eventuallyEq same.symm
  have dh:=sh.differentiableAt (by decide)
  have pos:=((coordinateToEuclidean.hasFDerivAt.comp z dx.hasFDerivAt).const_smul a)
  have rhs:=dB.add (dh.hasFDerivAt.smul_const m)
  have eq:=congrArg (fun L:ℂ→L[ℝ]E3=>L 1) (pos.unique (rhs.congr_of_eventuallyEq proj))
  refine ⟨dx,dh,?_⟩
  simpa [ContinuousLinearMap.smulRight_apply] using eq
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_continuous_transverse_original_radial_material_graph_has_the_actual_scaled_radial_derivative

