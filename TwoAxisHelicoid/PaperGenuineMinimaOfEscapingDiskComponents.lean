import TwoAxisHelicoid.PaperCentralOriginalBallDiskClassification
import TwoAxisHelicoid.PaperPhysicalSquaredRadiusHessian
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Manifold
open scoped Topology RealInnerProductSpace ContDiff Manifold
/-- Every bounded open ball component has an actual internal material
closest point. It is a critical point in the smooth physical chart. -/
theorem original_ball_component_has_radius_minimum (s:PaperSurface) {r:ℝ} (q:s.carrier)
    (inside:coordinateToEuclidean (s.position q)∈ball 0 r):
    let X:=coordinateToEuclidean ∘ s.position
    let V:=connectedComponentIn (X ⁻¹' ball 0 r) q
    ∃p∈V,(∀t∈V,‖X p‖≤‖X t‖) ∧
      fderiv ℝ (fun z=>‖X ((chartAt ℂ p).symm z)‖^2) ((chartAt ℂ p) p)=0 ∧
      ∀v:ℂ,inner ℝ (X p) (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p) v))=0:=by
  intro X V
  let _ : T2Space s.carrier:=s.closedEmbedding.isEmbedding.t2Space
  let _ : LocallyConnectedSpace s.carrier:=ChartedSpace.locallyConnectedSpace ℂ _
  have proper:IsProperMap X:=(surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding).isProperMap
  have ck:=proper.isCompact_preimage (isCompact_closedBall (0:E3) r)
  have kv:IsCompact (closure V):=ck.of_isClosed_subset isClosed_closure (closure_minimal
    ((connectedComponentIn_subset (X ⁻¹' ball 0 r) q).trans (preimage_mono ball_subset_closedBall)) ck.isClosed)
  have ov:IsOpen V:=(isOpen_ball.preimage proper.continuous).connectedComponentIn
  have qv:q∈V:=mem_connectedComponentIn inside
  obtain ⟨p,pc,minimum⟩:=kv.exists_isMinOn ⟨q,subset_closure qv⟩ proper.continuous.norm.continuousOn
  have pv:p∈V:=by
    by_contra missed
    have boundary:p∈frontier V:=⟨pc,fun h=>missed (interior_subset h)⟩
    have level:=component_frontier_lies_on_level (proper.continuous.dist (continuous_const (y:=(0:E3)))) boundary
    rw [dist_zero_right] at level
    have small:‖X q‖<r:=by simpa only [X,comp_apply,mem_ball,dist_zero_right] using inside
    have k:‖X p‖≤‖X q‖:=minimum (subset_closure qv)
    linarith
  let e:=chartAt ℂ p
  have ep:p∈e.source:=mem_chart_source ℂ p
  have wit:e p∈e.target:=e.map_source ep
  have back:e.symm (e p)=p:=e.left_inv ep
  have neighborhood:e.symm ⁻¹' V∈𝓝 (e p):=(e.continuousAt_symm wit).preimage_mem_nhds (back.symm ▸ ov.mem_nhds pv)
  have localMin:IsLocalMin (fun z=>‖X (e.symm z)‖^2) (e p):=by
    filter_upwards [neighborhood] with z hz
    rw [back]
    exact pow_le_pow_left₀ (norm_nonneg _) (minimum (subset_closure hz)) 2
  have critical:=localMin.fderiv_eq_zero
  refine ⟨p,pv,fun t ht=>minimum (subset_closure ht),critical,?_⟩
  intro v
  obtain ⟨sm,_⟩:=s.regular_charts p (e p) wit
  have law:=physical_squared_radius_first_derivative (sm.differentiableAt (by simp)) (0:E3) v
  simp only [sub_zero] at law
  change fderiv ℝ (fun z=>‖X (e.symm z)‖^2) (e p) v=2*inner ℝ (X (e.symm (e p))) (coordinateToEuclidean (fderiv ℝ (s.position ∘ e.symm) (e p) v)) at law
  rw [critical,back] at law
  change 0=2*inner ℝ (X p) (coordinateToEuclidean (fderiv ℝ (s.position ∘ e.symm) (e p) v)) at law
  linarith
/-- Any selected noncore component of arbitrarily large centered physical
balls eventually misses every fixed spatial compact ball, including its
whole closure. -/
theorem original_noncore_ball_components_escape_spatially (s:PaperSurface) (core:s.carrier) (L:ℝ):
    let X:=coordinateToEuclidean ∘ s.position
    ∃B:ℝ,0<B ∧ ∀r:ℝ,B≤r→∀q∈X ⁻¹' ball 0 r,q∉connectedComponentIn (X ⁻¹' ball 0 r) core→
      ∀p∈closure (connectedComponentIn (X ⁻¹' ball 0 r) q),L<‖X p‖:=by
  intro X
  let _ : LocallyConnectedSpace s.carrier:=ChartedSpace.locallyConnectedSpace ℂ _
  let _:=punctured_torus_is_path_connected s.modelTorus
  let _ : PathConnectedSpace s.carrier:=s.topologicalType.symm.pathConnectedSpace
  have proper:IsProperMap X:=(surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding).isProperMap
  obtain ⟨B,bp,h⟩:=compact_set_eventually_in_distinguished_ball_component X proper.continuous core (proper.isCompact_preimage (isCompact_closedBall (0:E3) L))
  refine ⟨B,bp,?_⟩
  intro r large q qin separate p hp
  let C:=connectedComponentIn (X ⁻¹' ball 0 r) core
  let V:=connectedComponentIn (X ⁻¹' ball 0 r) q
  have disj:V⊆Cᶜ:=by
    intro w hw hc
    have eq:V=C:=(connectedComponentIn_eq hw).trans (connectedComponentIn_eq hc).symm
    apply separate
    change q∈C
    rw [←eq]
    exact mem_connectedComponentIn qin
  have closed:closure V⊆Cᶜ:=closure_minimal disj (isOpen_ball.preimage proper.continuous).connectedComponentIn.isClosed_compl
  by_contra! small
  exact (closed hp) (h r large (show X p∈closedBall 0 L by simpa only [mem_closedBall,dist_zero_right] using small))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.original_ball_component_has_radius_minimum
#print axioms TwoAxisHelicoid.Paper.original_noncore_ball_components_escape_spatially

