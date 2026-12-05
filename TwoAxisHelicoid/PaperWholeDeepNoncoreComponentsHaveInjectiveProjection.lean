import TwoAxisHelicoid.PaperMaterialPathsTrappedByTheirTangentSections
import TwoAxisHelicoid.PaperTrueProjectionOfScaledNoncoreDisk
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Manifold
open scoped Topology ContDiff RealInnerProductSpace Manifold unitInterval

/-- Orthogonal projection is one-to-one on the whole extrinsic component
of any sufficiently deep noncore point, in its full bounded observation
ball. Its inverse on those points is a single continuous material section. -/
theorem deep_noncore_component_has_one_graph_for_all_its_original_points :
    ∃ε C:ℝ,0<ε ∧ 0<C ∧ ∀(s:PaperSurface)(core:s.carrier){N:E3→E3},IsGeometricUnitNormalField s.image N→
    let X:=coordinateToEuclidean ∘ s.position
    ∃B:ℝ,0<B ∧ ∀R:ℝ,B≤R→∀p:s.carrier,p∉connectedComponentIn (X ⁻¹' ball 0 R) core→
      let d:=‖X p‖
      let Y:=fun q:s.carrier=>d⁻¹ • X q
      let m:=N (X p)
      0<d→∀T:ℝ,0<T→(1+4*T)*(d/R)<ε→(4*C*T)*(d/R)≤1/4→
      let V:=connectedComponentIn (Y ⁻¹' ball (Y p) T) p
      let P:=fun q=>fixedNormalProjection m (Y q-Y p)
      ∃f:E3→s.carrier,f 0=p ∧ ContinuousOn f (ball 0 T) ∧ LeftInvOn f P V ∧ InjOn P V ∧
        (∀u∈ball 0 T,inner ℝ u m=0→P (f u)=u ∧ dist (Y (f u)) (Y p+u)≤16*C*(d/R)*‖u‖^2 ∧
          ‖N (X (f u))-m‖≤4*C*(d/R)*‖u‖):=by
  obtain ⟨ε,C,ep,cp,data⟩:=original_noncore_graph_sections_at_position_scale
  refine ⟨ε,C,ep,cp,?_⟩
  intro s core N normal X
  obtain ⟨B,bp,rows⟩:=data s core normal
  refine ⟨B,bp,?_⟩
  intro R large p miss d Y m dp T tp room angle V P
  obtain ⟨f,f0,fc,graph⟩:=rows R large p miss dp T tp room angle
  have unit:‖m‖=1:=normal.unit _ ⟨p,rfl⟩
  have frac:0≤d/R:=div_nonneg dp.le (bp.trans_le large).le
  have cf:0≤4*C*(d/R):=by positivity
  have trans(u:E3)(hu:u∈ball 0 T)(ort:inner ℝ u m=0):
      fixedNormalProjection m (Y (f u)-Y p)=u ∧ 0 < |inner ℝ m (N (X (f u)))|:=by
    obtain ⟨_,_,turn,pr⟩:=graph u hu ort
    have small:‖u‖≤T:=(mem_ball_zero_iff.mp hu).le
    have bd:4*C*(d/R)*‖u‖≤1/4:=(mul_le_mul_of_nonneg_left small cf).trans (by convert angle using 1;ring)
    have near:=abs_le.mp (unit_normal_close_implies_lift_cutoff unit (turn.trans bd))
    exact ⟨pr,lt_of_lt_of_le (by linarith only [near.1] : 0 < inner ℝ m (N (X (f u)))) (le_abs_self _)⟩
  let _ : LocallyPathConnectedSpace s.carrier:=ChartedSpace.locallyPathConnectedSpace ℂ _
  have yc:Continuous Y:=(coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous).const_smul d⁻¹
  have op:IsOpen V:=(isOpen_ball.preimage yc).connectedComponentIn
  have root:p∈V:=mem_connectedComponentIn (mem_ball_self tp)
  have paths:=op.isConnected_iff_isPathConnected.mp ⟨⟨p,root⟩,isPreconnected_connectedComponentIn⟩
  have inv:LeftInvOn f P V:=by
    intro q hq
    obtain ⟨γ,stays⟩:=paths.joinedIn p root q hq
    have bound(t:unitInterval):dist (Y (γ t)) (Y p)<T:=connectedComponentIn_subset (Y ⁻¹' ball (Y p) T) p (stays t)
    obtain ⟨u,hu,ort,hit⟩:=(true_tangent_section_traps_all_continuous_material_paths s normal (inv_pos.mpr dp) p unit f f0 fc trans γ.toContinuousMap γ.source bound) 1
    change f u=γ 1 at hit
    rw [γ.target] at hit
    have pr:P q=u:=hit ▸ (trans u hu ort).1
    rw [pr,hit]
  refine ⟨f,f0,fc,inv,inv.injOn,?_⟩
  intro u hu ort
  obtain ⟨_,dev,turn,pr⟩:=graph u hu ort
  exact ⟨pr,dev,turn⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.deep_noncore_component_has_one_graph_for_all_its_original_points
