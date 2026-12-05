import TwoAxisHelicoid.PaperNoncoreDiskTangentApproximation
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Manifold
open scoped Topology RealInnerProductSpace
theorem original_noncore_graph_sections_at_position_scale:
    ∃ε C:ℝ,0<ε ∧ 0<C ∧ ∀(s:PaperSurface)(core:s.carrier){N:E3→E3},IsGeometricUnitNormalField s.image N→
    let X:=coordinateToEuclidean ∘ s.position
    ∃B:ℝ,0<B ∧ ∀R:ℝ,B≤R→∀p:s.carrier,p∉connectedComponentIn (X ⁻¹' ball 0 R) core→
      let d:=‖X p‖
      0<d→∀T:ℝ,0<T→(1+4*T)*(d/R)<ε→(4*C*T)*(d/R)≤1/4→
      ∃g:E3→s.carrier,g 0=p ∧ ContinuousOn g (ball 0 T) ∧ ∀u∈ball 0 T,inner ℝ u (N (X p))=0→
        g u∈connectedComponentIn (X ⁻¹' ball 0 R) p ∧
        dist (d⁻¹ • X (g u)) (d⁻¹ • X p+u)≤16*C*(d/R)*‖u‖^2 ∧
        ‖N (X (g u))-N (X p)‖≤4*C*(d/R)*‖u‖ ∧ fixedNormalProjection (N (X p)) (d⁻¹ • X (g u)-d⁻¹ • X p)=u:=by
  obtain ⟨ε,C,ep,_,cp,raw⟩:=original_noncore_piece_has_large_flat_tangent_marks
  refine ⟨ε,C,ep,cp,?_⟩
  intro s core N normal X
  obtain ⟨B,bp,charts⟩:=raw s core normal
  refine ⟨B,bp,?_⟩
  intro R big p noncore d dp T tp sroom ang
  have rp:=bp.trans_le big
  have room:d+4*(d*T)<ε*R:=by
    have h:(1+4*T)*d/R<ε:=by simpa only [mul_div_assoc] using sroom
    linarith only [(div_lt_iff₀ rp).mp h]
  have angle:4*(C/R)*(d*T)≤1/4:=by convert ang using 1;ring
  obtain ⟨f,at0,cont,spec⟩:=charts R big p noncore (d*T) (mul_pos dp tp) room angle
  let g:=fun u:E3=>f (d • u)
  have maps:MapsTo (fun u:E3=>d • u) (ball 0 T) (ball 0 (d*T)):=by
    intro u hu
    rw [mem_ball,dist_zero_right,norm_smul,Real.norm_of_nonneg dp.le]
    exact mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hu) dp
  refine ⟨g,by change f (d • (0:E3))=p;rw [smul_zero,at0],cont.comp (show ContinuousOn (fun u:E3=>d • u) _ from (continuous_id.const_smul d).continuousOn) maps,?_⟩
  intro u hu ort
  obtain ⟨same,deviation,turn,projection⟩:=spec (d • u) (maps hu) (by rw [real_inner_smul_left,ort,mul_zero])
  rw [norm_smul,Real.norm_of_nonneg dp.le] at deviation turn
  have factor:dist (d⁻¹ • X (g u)) (d⁻¹ • X p+u)=d⁻¹*dist (X (g u)) (X p+d • u):=by
    rw [show d⁻¹ • X p+u=d⁻¹ • (X p+d • u) by rw [smul_add,smul_smul,inv_mul_cancel₀ dp.ne',one_smul],dist_eq_norm,←smul_sub,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr dp.le),dist_eq_norm]
  refine ⟨same,?_,?_,?_⟩
  · rw [factor]
    calc
      _≤d⁻¹*(16*(C/R)*(d*‖u‖)^2):=mul_le_mul_of_nonneg_left deviation (inv_nonneg.mpr dp.le)
      _=_:=by field_simp [dp.ne',rp.ne']
  · exact turn.trans_eq (by ring)
  · rw [←smul_sub,map_smul];change d⁻¹ • fixedNormalProjection (N (X p)) (X (f (d • u))-X p)=u
    rw [projection,smul_smul,inv_mul_cancel₀ dp.ne',one_smul]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.original_noncore_graph_sections_at_position_scale

