import TwoAxisHelicoid.PaperSmoothProjectedExteriorChart
import TwoAxisHelicoid.PaperProjectedChartAreaUpper
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Function Metric Topology Manifold Bundle MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace
theorem original_uniformly_transverse_end_has_quadratic_shell_area
    (s:PaperSurface) {N:E3→E3} (normal:IsGeometricUnitNormalField s.image N) {n:E3} (un:‖n‖=1) {δ R:ℝ} (dp:0<δ)
    (angle:∀p:s.carrier,R<‖coordinateToEuclidean (s.position p)‖→δ≤|inner ℝ n (N (coordinateToEuclidean (s.position p)))|):
    ∃K:ℝ,∀ᶠ r:ℝ in atTop,s.physicalRiemannianArea
      {q|r≤‖coordinateToEuclidean (s.position q)‖ ∧ ‖coordinateToEuclidean (s.position q)‖≤2*r}≤ENNReal.ofReal (K*r^2):=by
  let X:=coordinateToEuclidean ∘ s.position
  let P:=concentrationPlaneProjection un
  let G:=P ∘ X
  let r₀:=max R 0
  let U:={p:s.carrier|r₀<‖G p‖}
  obtain ⟨_,_,B,_,bound⟩:=original_uniformly_transverse_projection_is_proper s normal un dp angle
  obtain ⟨Φ,tgt,_,inv⟩:=original_transverse_exterior_has_single_smooth_chart s normal un dp angle
  let Ψ:PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ s.carrier 1:=
    ⟨Φ.toPartialEquiv,Φ.open_source,Φ.open_target,Φ.contMDiffOn_toFun.of_le (by simp),Φ.contMDiffOn_invFun.of_le (by simp)⟩
  change (Φ.symm:s.carrier→ℂ)=G at inv
  have target:Ψ.target=U:=tgt
  have coordinates(z:ℂ)(hz:z∈Ψ.source):G (Ψ z)=z:=by change G (Φ z)=z;rw [←inv];exact Φ.left_inv hz
  have angle'(p:s.carrier)(hp:p∈Ψ.target):δ≤|inner ℝ n (N (X p))|:=by
    rw [target] at hp
    exact angle p ((lt_of_le_of_lt (le_max_left R 0) hp).trans_le ((concentrationPlaneProjection_properties un).2.2.1 (X p)))
  let m:=modelHaar (E:=ℂ)
  let H:=ENNReal.ofReal ((1+1/δ)^2/(Measure.addHaarScalarFactor m volume:ℝ))
  let K:=H*m (closedBall (0:ℂ) 2)
  have kf:K≠⊤:=(ENNReal.mul_lt_top ENNReal.ofReal_lt_top (isCompact_closedBall (0:ℂ) 2).measure_lt_top).ne
  let C:=1+1/δ+1
  have cp:0≤C:=by dsimp [C];positivity
  refine ⟨K.toReal,?_⟩
  filter_upwards [eventually_gt_atTop (B+C*(B+r₀)),eventually_gt_atTop (0:ℝ)] with r huge pos
  let V:=Ψ.source∩closedBall (0:ℂ) (r*2)
  have vs:V⊆Ψ.source:=inter_subset_left
  have vm:MeasurableSet V:=Ψ.open_source.measurableSet.inter measurableSet_closedBall
  have inside:{q:s.carrier|r≤‖X q‖ ∧ ‖X q‖≤2*r}⊆Ψ '' V:=by
    intro q hq
    have gt:r₀<‖G q‖:=by
      by_contra! bad
      have penalty:=mul_le_mul_of_nonneg_left (add_le_add_right bad B) cp
      have b:‖X q‖≤B+C*(B+‖G q‖):=bound q
      linarith only [huge,hq.1,b,penalty]
    have qt:q∈Ψ.target:=target ▸ gt
    have inv':(Ψ.symm:s.carrier→ℂ)=G:=inv
    refine ⟨Ψ.symm q,⟨Ψ.map_target qt,?_⟩,Ψ.right_inv qt⟩
    rw [mem_closedBall,dist_zero_right,inv',mul_comm]
    exact ((concentrationPlaneProjection_properties un).2.2.1 (X q)).trans hq.2
  have area:=actual_uniformly_transverse_chart_physical_area_upper s normal un dp Ψ angle' coordinates vm vs
  have disk:m (closedBall (0:ℂ) (r*2))=ENNReal.ofReal (r^2)*m (closedBall (0:ℂ) 2):=by
    rw [Measure.addHaar_closedBall_mul_of_pos m _ pos,Complex.finrank_real_complex]
  calc
    _ ≤ s.physicalRiemannianArea (Ψ '' V):=measure_mono inside
    _ ≤ H*m V:=area
    _ ≤ H*m (closedBall (0:ℂ) (r*2)):=mul_le_mul_of_nonneg_left (measure_mono inter_subset_right) bot_le
    _=K*ENNReal.ofReal (r^2):=by rw [disk];change H*(_*_)=(_*_)*_;ac_rfl
    _=_:=by rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal kf]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.original_uniformly_transverse_end_has_quadratic_shell_area

