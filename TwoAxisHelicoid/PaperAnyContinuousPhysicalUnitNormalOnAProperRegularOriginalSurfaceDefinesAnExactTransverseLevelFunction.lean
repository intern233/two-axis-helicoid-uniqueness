import TwoAxisHelicoid.PaperThePhysicalCirclePhaseLiftsToAMaterialLevelFunctionWithExactLocalSignedNormalCoordinates
import TwoAxisHelicoid.PaperTheDerivativeOfAnActualSignedNormalCoordinateIsThePhysicalUnitConormal
import TwoAxisHelicoid.OriginalRegularChartNormals
import TwoAxisHelicoid.TubePushOffDistance
import TwoAxisHelicoid.PaperRawNormalWithHarmonicAreaCharts
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- A continuous true unit normal is smooth in every regular material chart. -/
theorem a_continuous_true_unit_normal_is_smooth_in_each_regular_original_chart
    {M:Type*}[TopologicalSpace M][ChartedSpace ℂ M]
    {Y:M→Fin 3→ℝ}{N:M→E3}(cn:Continuous N)
    (normal:∀q,TubeUnitNormalAt Y q (N q))
    {e:OpenPartialHomeomorph M ℂ}(reg:RegularImmersionChart Y e){z:ℂ}(az:z∈e.target) :
    ContDiffAt ℝ 1 (N ∘ e.symm) z := by
  let m:=euclideanUnitChartNormal (Y ∘ e.symm)
  have sm:ContDiffAt ℝ 1 m z:=euclideanUnitChartNormal_contDiffAt ((reg z az).1.of_le (by norm_num)) (reg z az).2
  have nz:m z≠0:=by intro eq;have one:‖m z‖=1:=euclideanUnitChartNormal_unit (reg z az).2;simp [eq] at one
  have signs:∀ᶠ w in 𝓝 z,(N ∘ e.symm) w=m w ∨ (N ∘ e.symm) w= -m w:=by
    filter_upwards [e.open_target.mem_nhds az] with w hw
    simpa only [e.right_inv hw,Function.comp_apply,m] using tubeUnitNormalAt_eq reg (e.map_target hw) (normal (e.symm w))
  rcases continuous_sign_choice_germ (cn.continuousAt.comp (e.symm.continuousAt az)) sm.continuousAt nz signs with h|h
  · exact sm.congr_of_eventuallyEq h
  · exact sm.neg.congr_of_eventuallyEq h

/-- Actual embedded material points are precisely the half-integral
levels of one genuine ambient real function. Its gradient along the
surface is the same positive multiple of the selected physical normal. -/
theorem an_oriented_proper_regular_surface_has_an_ambient_level_function_with_its_exact_oriented_normal_derivative
    {M:Type*}[TopologicalSpace M][ChartedSpace ℂ M]{Y:M→Fin 3→ℝ}
    (emb:IsClosedEmbedding Y)(reg:∀q,RegularImmersionChart Y (chartAt ℂ q))
    {N:M→E3}(cn:Continuous N)(normal:∀q,TubeUnitNormalAt Y q (N q))
    (x:E3) {R:ℝ}(rp:0<R) :
    let X:=coordinateToEuclidean ∘ Y
    ∃ k>0,∃ F:E3→ℝ,ContinuousOn F (ball x R) ∧
      (∀y∈ball x R,(F y:AddCircle (1:ℝ))=((1/2:ℝ):AddCircle (1:ℝ)) ↔ y∈range X) ∧
      ∀p:M,X p∈ball x R → ContDiffAt ℝ 1 F (X p) ∧
        ∀v:E3,fderiv ℝ F (X p) v=k*inner ℝ v (N p) := by
  intro X
  have closed:IsClosedEmbedding X:=surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp emb
  let K:=X ⁻¹' closedBall x (R+2)
  have kc:IsCompact K:=closed.isProperMap.isCompact_preimage (isCompact_closedBall _ _)
  have unit (p:M):‖N p‖=1:=(normal p).1
  have data (p:M) :
      let e:=chartAt ℂ p
      let z:=e p
      ContDiffAt ℝ 1 (X ∘ e.symm) z ∧ ContDiffAt ℝ 1 (N ∘ e.symm) z ∧
        Injective (fderiv ℝ (X ∘ e.symm) z) ∧ ‖N p‖=1 ∧
          ∀v,inner ℝ (fderiv ℝ (X ∘ e.symm) z v) (N p)=0 := by
    intro e z
    have hsrc:=mem_chart_source ℂ p
    have hz:e p∈e.target:=e.map_source hsrc
    refine ⟨coordinateToEuclidean.contDiff.contDiffAt.comp z ((reg p z hz).1.of_le (by norm_num)),
      a_continuous_true_unit_normal_is_smooth_in_each_regular_original_chart cn normal (reg p) hz,
      tube_chart_position_injective (reg p) hz,unit p,?_⟩
    intro v
    rcases tubeUnitNormalAt_eq (reg p) hsrc (normal p) with h|h
    · rw [h,real_inner_comm];exact tube_chart_normal_tangent (reg p) hz v
    · rw [h,inner_neg_right,real_inner_comm];simp only [neg_eq_zero];exact tube_chart_normal_tangent (reg p) hz v
  obtain ⟨U,r,signed,uo,ku,rpos,tube,cs,coord,C1⟩ :=
    compact_regular_core_signed_tube kc closed.injective.injOn (fun p _=>data p)
  obtain ⟨δ,dp,F,cF,mid,localEq⟩ :=
    a_proper_oriented_embedded_material_sheet_has_a_real_level_function_on_a_ball X N closed.continuous cn closed.isProperMap unit x rp ku rpos tube cs coord
  refine ⟨(2*δ)⁻¹,by positivity,F,cF,mid,?_⟩
  intro p hp
  have kp:p∈K:=mem_closedBall.mpr (by linarith only [mem_ball.mp hp])
  let e:=chartAt ℂ p
  let z:=e p
  have src:p∈e.source:=mem_chart_source ℂ p
  have hz:z∈e.target:=e.map_source src
  have ez:e.symm z=p:=e.left_inv src
  have cz : ContinuousAt (fun v:ℂ×ℝ=>e.symm v.1) (z,0) := ContinuousAt.comp (f:=Prod.fst) (g:=e.symm) (x:=(z,0)) (e.symm.continuousAt hz) continuous_fst.continuousAt
  have law:∀ᶠ v:ℂ×ℝ in 𝓝 (z,0),signed ((X ∘ e.symm) v.1+v.2 • (N ∘ e.symm) v.1)=v.2:=by
    have inside:∀ᶠ v:ℂ×ℝ in 𝓝 (z,0),e.symm v.1∈U := cz (uo.mem_nhds (show e.symm z∈U by rw [ez];exact ku kp))
    have small:∀ᶠ v:ℂ×ℝ in 𝓝 (z,0),v.2∈ball (0:ℝ) r:=continuous_snd.continuousAt (isOpen_ball.mem_nhds (mem_ball_self rpos))
    filter_upwards [inside,small] with v hv ht
    exact coord ⟨(e.symm v.1,v.2),hv,ht⟩
  have dat:=data p
  have sm:= (C1 p kp).1
  have same := (localEq p hp).2
  have dsigned : ∀v:E3,fderiv ℝ signed (X p) v=inner ℝ v (N p) := by
    have id:=the_differential_of_a_true_signed_normal_tube_coordinate_is_its_unit_normal dat.1 dat.2.1 dat.2.2.1
      (show ‖(N ∘ e.symm) z‖=1 by rw [Function.comp_apply,ez];exact unit p)
      (fun v=>by change inner ℝ _ (N (e.symm z))=0;rw [ez];exact dat.2.2.2.2 v)
      (show DifferentiableAt ℝ signed ((X ∘ e.symm) z) by rw [Function.comp_apply,ez];exact sm.differentiableAt (by norm_num)) law
    change ∀ v:E3, fderiv ℝ signed (X (e.symm z)) v=inner ℝ v (N (e.symm z)) at id
    rwa [ez] at id
  have germ:F=ᶠ[𝓝 (X p)] fun y=>F (X p)+(2*δ)⁻¹*signed y:=by
    filter_upwards [same] with y h
    rw [h,div_eq_inv_mul]
  refine ⟨(contDiffAt_const.add (contDiffAt_const.mul sm)).congr_of_eventuallyEq germ,?_⟩
  intro v
  have diff:=((sm.differentiableAt (by norm_num)).hasFDerivAt.const_mul ((2*δ)⁻¹)).const_add (F (X p))
  have deriv:= (diff.congr_of_eventuallyEq germ).fderiv
  rw [deriv]
  simpa only [_root_.smul_apply,smul_eq_mul] using congrArg (fun t:ℝ=>(2*δ)⁻¹*t) (dsigned v)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.an_oriented_proper_regular_surface_has_an_ambient_level_function_with_its_exact_oriented_normal_derivative

