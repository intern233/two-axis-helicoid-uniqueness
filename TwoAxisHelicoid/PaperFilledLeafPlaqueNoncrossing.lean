import TwoAxisHelicoid.PaperFilledLeafPlaqueGerm
import Mathlib.Topology.Connected.Clopen

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology ContDiff

theorem sign_trichotomy_of_locally_open_zeros {T:Type*} [TopologicalSpace T] [PreconnectedSpace T]
    (f:T→ℝ) (cf:Continuous f) (zeros:IsOpen {t|f t=0}) :
    (∀ t,f t<0) ∨ (∀ t,f t=0) ∨ (∀ t,0<f t) := by
  by_cases has:(Set.Nonempty {t|f t=0})
  · have cl:IsClosed {t|f t=0}:=isClosed_eq cf continuous_const
    have e: {t|f t=0}=univ:=(show IsClopen _ from ⟨cl,zeros⟩).eq_univ has
    exact Or.inr (Or.inl (fun t=>show t∈{t|f t=0} from e ▸ mem_univ t))
  have ne:∀t,f t≠0:=fun t h=>has ⟨t,h⟩
  have cl:IsClosed {t|0<f t}:=by
    have e:{t|0<f t}={t|0≤f t}:=by
      ext t
      change 0<f t ↔ 0≤f t
      exact ⟨le_of_lt,fun h=>lt_of_le_of_ne h (ne t).symm⟩
    rw [e]
    exact isClosed_le continuous_const cf
  by_cases pos:(Set.Nonempty {t|0<f t})
  · have eq: {t|0<f t}=univ:=(show IsClopen _ from ⟨cl,isOpen_lt continuous_const cf⟩).eq_univ pos
    exact Or.inr (Or.inr (fun t=>show t∈{t|0<f t} from eq ▸ mem_univ t))
  · exact Or.inl (fun t=>lt_of_le_of_ne (le_of_not_gt (fun h=>pos ⟨t,h⟩)) (ne t))

/-- Every connected intrinsic portion inside the graph cylinder either lies
entirely on the plaque or strictly on one fixed side, including whenever
the same underlying regular leaf returns to the cylinder. -/
theorem BlowdownRegularAtlas.filled_leaf_connected_piece_does_not_cross_plaque
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (regular:∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ n in atTop,∀ q:s.carrier,
      a n • coordinateToEuclidean (s.position q)∈V → surfaceCurvatureScale (fun w=>a n • s.position w) q≤B)
    {x:E3} (reg:x∈L \ S) {o:E3} {r:ℝ} (P:RawSingularCenteredGraph A o r) :
    letI:=(A.removableLeafChartCore finer regular reg).toTopologicalSpace
    ∀ K:Set (RemovableLeafPoint (A.leaf x) S),IsPreconnected K →
      (∀ q∈K,P.basePoint q.position∈ball (0:ℂ) r) →
      (∀ q∈K,P.heightGap q.position<0) ∨ (∀ q∈K,P.heightGap q.position=0) ∨ (∀ q∈K,0<P.heightGap q.position) := by
  let _:=(A.removableLeafChartCore finer regular reg).toTopologicalSpace
  let _:=(A.removableLeafChartCore finer regular reg).toChartedSpace
  let _:=A.removableLeaf_isManifold finer regular reg
  let _:=A.removableLeaf_hausdorff finer regular reg
  let _:=(A.removableLeaf_connected_countable finer regular reg).1
  let _:=intrinsicSurfaceMetric (A.removableLeafInducedMetric finer regular reg)
  have cx:Continuous (@RemovableLeafPoint.position (A.leaf x) S):=(A.filled_leaf_position_nonexpanding finer regular reg).continuous
  intro K connected inside
  let _:=Subtype.preconnectedSpace connected
  let f:K→ℝ:=fun t=>P.heightGap t.val.position
  have cf:Continuous f:=P.heightGap_continuousOn.comp_continuous (cx.comp continuous_subtype_val) (fun t=>inside _ t.property)
  have zeros:IsOpen {t|f t=0}:=by
    apply isOpen_iff_mem_nhds.mpr
    intro t h
    let v:=P.basePoint t.val.position
    let Z:=P.patch (le_refl r)
    have germ:=A.filled_leaf_position_germ_of_minimal_patch finer regular reg t.val Z isOpen_ball
      (inside _ t.property) (P.position_of_zero_gap h)
    have hz:{y|P.heightGap y=0}∈Filter.map (coordinateToEuclidean ∘ Z.toFun) (𝓝 v):=
      show ∀ᶠ w in 𝓝 v,P.heightGap (coordinateToEuclidean (Z.toFun w))=0 from Eventually.of_forall P.heightGap_on_plaque
    rw [←germ] at hz
    exact continuous_subtype_val.continuousAt.preimage_mem_nhds hz
  rcases sign_trichotomy_of_locally_open_zeros f cf zeros with neg|eq|pos
  · exact Or.inl (fun q h=>neg ⟨q,h⟩)
  · exact Or.inr (Or.inl (fun q h=>eq ⟨q,h⟩))
  · exact Or.inr (Or.inr (fun q h=>pos ⟨q,h⟩))

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.filled_leaf_connected_piece_does_not_cross_plaque
