import TwoAxisHelicoid.PaperOriginalSingleLeafFilledExactFlux
import TwoAxisHelicoid.PaperSingleLeafPuncturedProperness
import TwoAxisHelicoid.PaperFilledLeafAllParameterTangents
import TwoAxisHelicoid.PaperFilledLeafRegularEmbedding
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology RealInnerProductSpace Manifold ContDiff

/-- Any previously chosen conormal and primitive on the intrinsic filled
leaf has an exact spatial representative on its actual single regular
leaf, with both fields agreeing pointwise. -/
theorem BlowdownRegularAtlas.every_filled_primitive_restricts_to_physical_single_leaf
    {s:PaperSurface}{a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    {P L:Set E3} (A:BlowdownRegularAtlas s a l P L)
    (regular:∀x∉P,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V→
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    {x:E3}(xr:x∈L\P)(N:s.carrier→E3)(nc:Continuous N)(un:∀p,‖N p‖=1)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    (single:∀y∈A.leaf x,¬HasDoubleNormalSheets s N a l P L y):
    letI:=(A.removableLeafChartCore finer regular xr).toTopologicalSpace
    ∀h:FilledLeafExactConormal (A.leaf x) P,∃R:PhysicalLeafConormalData (A.leaf x),
      ∀q:RemovableLeafPoint (A.leaf x) P,q.position∈A.leaf x→R.normal q.position=h.normal q ∧ R.primitive q.position=h.primitive q:=by
  classical
  let D:=A.leaf x
  let _:=A.intrinsicLeafTopology xr
  let _:=(A.removableLeafChartCore finer regular xr).toTopologicalSpace
  intro h
  let i:=IntrinsicBlowdownLeaf.toRemovable (A:=A) (x:=x)
  let j:D→IntrinsicBlowdownLeaf A x:=fun y=>⟨y.val,y.property⟩
  have ce:Continuous i:=(A.regularLeaf_openEmbedding_in_removableLeaf finer regular xr).continuous
  have cj:Continuous j:=(A.single_leaf_position_isEmbedding finer xr (fun y hy=>regular y hy.2) hits N nc un orth single).isInducing.continuous_iff.mpr continuous_subtype_val
  let base:IntrinsicBlowdownLeaf A x:=⟨x,A.mem_leaf_self x⟩
  let f:=fun y:E3=>if hy:y∈D then i (j ⟨y,hy⟩) else i base
  have atD(y:E3)(hy:y∈D):f y=i (j ⟨y,hy⟩):=by simp [f,hy]
  have pos(y:E3)(hy:y∈D):(f y).position=y:=by rw [atD y hy];rfl
  have cf:ContinuousOn f D:=by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact (ce.comp cj).congr fun y=>(atD y y.property).symm
  have test {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Z:E→RawSpatialCoordinates}{t:E}
      {T:E→L[ℝ]RawSpatialCoordinates}(der:HasFDerivAt Z T t)(near:∀ᶠ w in 𝓝 t,coordinateToEuclidean (Z w)∈D):
      let γ:=f ∘ coordinateToEuclidean ∘ Z
      ContinuousAt γ t ∧ HasFDerivAt (RemovableLeafPoint.cartesian ∘ γ) T t:=by
    intro γ
    have cZ:ContinuousAt (coordinateToEuclidean ∘ Z) t:=coordinateToEuclidean.continuous.continuousAt.comp der.continuousAt
    refine ⟨(cf.continuousWithinAt near.self_of_nhds).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨cZ.tendsto,near⟩),?_⟩
    refine der.congr_of_eventuallyEq (near.mono (fun w hw=>?_))
    change surfaceCartesianEquiv (f (coordinateToEuclidean (Z w))).position=Z w
    rw [pos _ hw];rfl
  have perp:=A.filled_leaf_parameter_tangents_are_orthogonal finer regular xr h.normal h.orthogonal
  refine ⟨⟨h.normal ∘ f,h.primitive ∘ f,h.continuous_normal.comp_continuousOn cf,
    h.continuous_primitive.comp_continuousOn cf,fun y _=>h.unit (f y),?_,?_⟩,?_⟩
  · intro Z t T der near v
    obtain ⟨ct,dv⟩:=test der near
    exact perp ℂ _ t T ct dv v
  · intro E _ _ Z t T der near
    obtain ⟨ct,dv⟩:=test der near
    exact h.differential E _ t T ct dv
  · intro q hq
    have eq:f q.position=q:=RemovableLeafPoint.ext (pos _ hq)
    exact ⟨congrArg h.normal eq,congrArg h.primitive eq⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.every_filled_primitive_restricts_to_physical_single_leaf
