import TwoAxisHelicoid.PaperArbitraryFilledConormalOnSinglePhysicalLeaf
import TwoAxisHelicoid.PaperPhysicalAxialTurnPreservesConnectedSections
import TwoAxisHelicoid.PaperFilledLeafPlaqueNoncrossing
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology RealInnerProductSpace Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- The physical rotation restricts to an actual homeomorphism of the
intrinsic component of a nonsingular level through its axial point,
including all of the topology used for the conjugate coordinate. -/
theorem BlowdownRegularAtlas.intrinsic_axial_level_component_carries_true_involution
    {s:PaperSurface}{a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    {P L:Set E3} (A:BlowdownRegularAtlas s a l P L)
    (regular:∀x∉P,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V→
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    {x:E3}(xr:x∈L\P)(N:s.carrier→E3)(nc:Continuous N)(un:∀p,‖N p‖=1)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    (single:∀y∈A.leaf x,¬HasDoubleNormalSheets s N a l P L y)
    {m:E3}(axis:m=e1 ∨ m=e3)(inv:trueMaterialAxisHalfTurn m '' A.leaf x=A.leaf x)
    {t:ℝ}(miss:∀y∈P,inner ℝ y m≠t):
    letI:=(A.removableLeafChartCore finer regular xr).toTopologicalSpace
    ∀p:(fun q:RemovableLeafPoint (A.leaf x) P=>inner ℝ q.position m) ⁻¹' {t},p.val.position=t • m→
      ∃e:connectedComponent p ≃ₜ connectedComponent p, Involutive e ∧
        ∀q,(e q).val.val.position=trueMaterialAxisHalfTurn m q.val.val.position:=by
  let _:=A.intrinsicLeafTopology xr
  let _:=(A.removableLeafChartCore finer regular xr).toTopologicalSpace
  let _:=(A.removableLeafChartCore finer regular xr).toChartedSpace
  let _:=A.removableLeaf_isManifold finer regular xr
  let _:=A.removableLeaf_hausdorff finer regular xr
  let _:=(A.removableLeaf_connected_countable finer regular xr).1
  let _:=intrinsicSurfaceMetric (A.removableLeafInducedMetric finer regular xr)
  let H:=trueMaterialAxisHalfTurn m
  let D:=A.leaf x
  let V:=(fun q:RemovableLeafPoint D P=>inner ℝ q.position m) ⁻¹' {t}
  let f:=@RemovableLeafPoint.position D P
  have cf:Continuous f:=(A.filled_leaf_position_nonexpanding finer regular xr).continuous
  let j:D→IntrinsicBlowdownLeaf A x:=fun y=>⟨y.val,y.property⟩
  have cj:Continuous j:=(A.single_leaf_position_isEmbedding finer xr (fun y hy=>regular y hy.2) hits N nc un orth single).isInducing.continuous_iff.mpr continuous_subtype_val
  let lift:=IntrinsicBlowdownLeaf.toRemovable (A:=A) (x:=x) ∘ j
  have cl:Continuous lift:=(A.regularLeaf_openEmbedding_in_removableLeaf finer regular xr).continuous.comp cj
  have onD(w:V):w.val.position∈D:=w.val.lies.elim id fun h=>(miss _ h.1 w.property).elim
  have Hdata:=true_axis_half_turn_acts_on_positions_and_conormal_cross_products axis
  have height(y:E3):inner ℝ (H y) m=inner ℝ y m:=((congrArg (fun u=>inner ℝ (H y) u) Hdata.1).symm.trans (H.inner_map_map ..))
  let a:V→D:=fun w=>⟨H w.val.position,image_subset_iff.mp inv.subset (onD w)⟩
  have ca:Continuous a:=(H.continuous.comp (cf.comp continuous_subtype_val)).subtype_mk _
  let b:V→V:=fun w=>⟨lift (a w),(height w.val.position).trans w.property⟩
  have cb:Continuous b:=(cl.comp ca).subtype_mk _
  have loc(w:V):(b w).val.position=H w.val.position:=rfl
  have twice:Involutive b:=fun w=>Subtype.ext (RemovableLeafPoint.ext ((loc (b w)).trans ((congrArg H (loc w)).trans (Hdata.2.1 _))))
  intro p hp
  have fix:b p=p:=Subtype.ext (RemovableLeafPoint.ext (by rw [loc,hp,map_smul,Hdata.1]))
  have maps:MapsTo b (connectedComponent p) (connectedComponent p):=by simpa only [fix] using cb.mapsTo_connectedComponent p
  let e:connectedComponent p→connectedComponent p:=fun q=>⟨b q.val,maps q.property⟩
  have ce:Continuous e:=(cb.comp continuous_subtype_val).subtype_mk _
  have invE:Involutive e:=fun q=>Subtype.ext (twice q.val)
  exact ⟨⟨⟨e,e,invE,invE⟩,ce,ce⟩,invE,fun q=>loc q.val⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.intrinsic_axial_level_component_carries_true_involution
