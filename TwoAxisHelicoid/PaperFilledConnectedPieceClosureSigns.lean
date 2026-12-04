import TwoAxisHelicoid.PaperFilledLeafPlaqueNoncrossing
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex Bundle Manifold
open scoped Topology ContDiff Manifold
open DifferentialGeometry
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

private theorem le_on_closure_at {T:Type*} [PseudoMetricSpace T] {K:Set T} (f:T→ℝ) {y:T}
    (cl:y∈closure K) (cf:ContinuousAt f y) (bd:∀ z∈K,f z≤0):f y≤0:=by
  obtain ⟨z,zin,cv⟩:=mem_closure_iff_seq_limit.mp cl
  exact le_of_tendsto (cf.tendsto.comp cv) (Eventually.of_forall (fun n=>bd _ (zin n)))

/-- The ambient closure of a connected piece of a genuine filled leaf
cannot have two points separated by a plaque spanning a neighborhood
of the whole piece, even when neither point belongs to the filled leaf. -/
theorem BlowdownRegularAtlas.filled_connected_closure_does_not_straddle
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (regular:∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ n in atTop,∀ q:s.carrier,
      a n • coordinateToEuclidean (s.position q)∈V → surfaceCurvatureScale (fun w=>a n • s.position w) q≤B)
    {x:E3} (reg:x∈L \ S) {b:E3} {r:ℝ} (P:RawSingularCenteredGraph A b r) :
    letI:=(A.removableLeafChartCore finer regular reg).toTopologicalSpace
    ∀ (K:Set (RemovableLeafPoint (A.leaf x) S)) (U:Set E3),IsPreconnected K → IsOpen U →
      RemovableLeafPoint.position '' K ⊆ U → U⊆P.basePoint ⁻¹' ball (0:ℂ) r →
      ∀ v∈closure (RemovableLeafPoint.position '' K) ∩ U,∀ w∈closure (RemovableLeafPoint.position '' K) ∩ U,
        0≤P.heightGap v * P.heightGap w := by
  let _:=(A.removableLeafChartCore finer regular reg).toTopologicalSpace
  intro K U pc op ins chart v hv w hw
  let C:=RemovableLeafPoint.position '' K
  have cont (t:E3) (ht:t∈U):ContinuousAt P.heightGap t:=P.heightGap_continuousOn.continuousAt
    (Filter.mem_of_superset (op.mem_nhds ht) chart)
  have lower (h:∀ t∈K,P.heightGap t.position≤0) (z:E3) (hz:z∈closure C∩U):P.heightGap z≤0:=by
    apply le_on_closure_at _ hz.1 (cont _ hz.2)
    rintro y ⟨t,ht,rfl⟩
    exact h _ ht
  have upper (h:∀ t∈K,0≤P.heightGap t.position) (z:E3) (hz:z∈closure C∩U):0≤P.heightGap z:=by
    have val:(fun p=> -P.heightGap p) z≤0:=by
      apply le_on_closure_at _ hz.1 (cont _ hz.2).neg
      rintro y ⟨t,ht,rfl⟩
      exact neg_nonpos.mpr (h _ ht)
    exact neg_nonpos.mp val
  rcases A.filled_leaf_connected_piece_does_not_cross_plaque finer regular reg P K pc
    (fun t ht=>chart (ins ⟨t,ht,rfl⟩)) with h|h|h
  · exact mul_nonneg_of_nonpos_of_nonpos (lower (fun z hz=>(h z hz).le) v hv) (lower (fun z hz=>(h z hz).le) w hw)
  · exact mul_nonneg (upper (fun z hz=>(h z hz).ge) v hv) (upper (fun z hz=>(h z hz).ge) w hw)
  · exact mul_nonneg (upper (fun z hz=>(h z hz).le) v hv) (upper (fun z hz=>(h z hz).le) w hw)

theorem pair_cover_of_no_middle_coordinate {T:Type*} [Nonempty T] (D:Set T) (f:T→ℝ) (inj:Set.InjOn f D)
    (no:∀ x∈D,∀ b∈D,∀ y∈D,f x<f b → f b<f y → False) : ∃ x y:T,D⊆{x,y} := by
  classical
  by_cases h:∃ x∈D,∃ y∈D,f x<f y
  · obtain ⟨x,hx,y,hy,lt⟩:=h
    refine ⟨x,y,?_⟩
    intro z hz
    by_cases eq:f z=f x
    · exact Or.inl (inj hz hx eq)
    by_cases eq':f z=f y
    · exact Or.inr (inj hz hy eq')
    rcases lt_or_gt_of_ne eq with lo|hi
    · exact (no z hz x hx y hy lo lt).elim
    rcases lt_or_gt_of_ne eq' with lo|hi'
    · exact (no x hx z hz y hy hi lo).elim
    · exact (no x hx y hy z hz lt hi').elim
  by_cases has:D.Nonempty
  · obtain ⟨x,hx⟩:=has
    refine ⟨x,x,?_⟩
    intro z hz
    by_cases eq:f z=f x
    · exact Or.inl (inj hz hx eq)
    rcases lt_or_gt_of_ne eq with lo|hi
    · exact (h ⟨z,hz,x,hx,lo⟩).elim
    · exact (h ⟨x,hx,z,hz,hi⟩).elim
  · exact ⟨Classical.ofNonempty,Classical.ofNonempty,fun z hz=>(has ⟨z,hz⟩).elim⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.filled_connected_closure_does_not_straddle
#print axioms TwoAxisHelicoid.Paper.pair_cover_of_no_middle_coordinate
