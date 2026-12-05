import TwoAxisHelicoid.PaperACoherentLimitOfTrueOriginalMaterialPathsAtAFirstMergerSecondaryScaleCanMeetASingularHeightAndDepartOnlyByPassingThroughItsUniqueCurvatureSingularity
import TwoAxisHelicoid.PaperRectifiableOriginalMaterialPath
import TwoAxisHelicoid.PaperLipschitzSameFilterCompactness
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace NNReal ENNReal

/-- A bounded-length real material path in a fixed compact set disjoint
from the exceptional spatial point cannot cross a fixed positive distance
on both sides of that point's singular height. No restrictions are made
on other singular points of the window. -/
theorem actual_rectifiable_paths_crossing_both_sides_of_a_secondary_singular_height_in_a_compact_window_avoiding_that_unique_singularity_have_unbounded_length
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {w n:E3}(nz:w≠0)(wh:inner ℝ w n=0)(flat:IsFlatBlowdownPlane D.atlas n 0)
    {N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    (q:ℕ→s.carrier){t:ℕ→ℝ}(tp:∀i,0<t i)(tz:Tendsto t (D.l:Filter ℕ) (𝓝 0)):
    let o:=fun i=>a i • coordinateToEuclidean (s.position (q i))
    let b:=fun i=>a i/t i
    let Z:=fun i=>coordinateToEuclidean ∘ centeredCurvatureDilation s.position (q i) (b i)
    let S:=ActualSecondaryCurvatureConcentrations s a t o (D.l:Filter ℕ)
    let H:=fun x:E3=>inner ℝ n x
    Tendsto o (D.l:Filter ℕ) (𝓝 w)→∀z∈S,∀K:Set E3,IsCompact K→z∉K→
    ∀B:ℝ≥0,∀ε>0,∀ᶠ i in (D.l:Filter ℕ),∀γ:C(unitInterval,s.carrier),
      (∀v,Z i (γ v)∈K)→(∃u,H (Z i (γ u))≤H z-ε)→(∃v,H z+ε≤H (Z i (γ v)))→
      (B:ℝ≥0∞)<eVariationOn (Z i ∘ γ) univ := by
  classical
  intro o b Z S H ow z zs K compact out B ε ep
  let Good:=fun i=>∃f:C(unitInterval,s.carrier),LipschitzWith B (Z i ∘ f) ∧
    (∀v,Z i (f v)∈K) ∧ (∃u,H (Z i (f u))≤H z-ε) ∧ (∃v,H z+ε≤H (Z i (f v)))
  by_contra no
  have event:∀ᶠ i in (D.l:Filter ℕ),Good i:=by
    filter_upwards [Ultrafilter.eventually_not.mpr no] with i bad
    push Not at bad
    obtain ⟨γ,inside,⟨u,low⟩,⟨v,hi⟩,length⟩:=bad
    have emb:IsEmbedding (Z i):=surfaceCartesianEquiv.symm.toHomeomorph.isEmbedding.comp (centeredCurvatureDilation_closedEmbedding s.closedEmbedding (q i) (div_pos (D.marks.positive i) (tp i))).isEmbedding
    obtain ⟨f,_,rangeEq,lip⟩:=rectifiable_material_path_lipschitz_trace emb γ B length
    obtain ⟨u',eu⟩:=rangeEq.symm ▸ (show γ u∈range γ from mem_range_self _)
    obtain ⟨v',ev⟩:=rangeEq.symm ▸ (show γ v∈range γ from mem_range_self _)
    exact ⟨f,lip,fun j=>by obtain ⟨k,eq⟩:=rangeEq ▸ (show f j∈range f from mem_range_self _);exact eq ▸ inside k,
      ⟨u',by rw [eu];exact low⟩,⟨v',by rw [ev];exact hi⟩⟩
  let f:=fun i=>if good:Good i then good.choose else ContinuousMap.const unitInterval (q i)
  have facts(i:ℕ)(good:Good i):LipschitzWith B (Z i ∘ f i) ∧ (∀v,Z i (f i v)∈K) ∧
      (∃u,H (Z i (f i u))≤H z-ε) ∧ (∃v,H z+ε≤H (Z i (f i v))):=by simpa only [f,dite_eq_left good] using good.choose_spec
  let F:=fun i=>if Good i then Z i ∘ f i else fun _=>0
  have lip(i:ℕ):LipschitzWith B (F i):=by
    by_cases yes:Good i
    · simpa only [F,ite_eq_left yes] using (facts i yes).1
    · simpa only [F,ite_eq_right yes] using ((LipschitzWith.const (0:E3)).weaken (show (0:ℝ≥0)≤B from bot_le))
  obtain ⟨C,cap⟩:=compact.exists_bound_of_continuousOn (f:=id) continuous_id.continuousOn
  have bounds(i:ℕ)(j:unitInterval):‖F i j‖≤|C|:=by
    by_cases yes:Good i
    · simpa only [F,ite_eq_left yes,Function.comp_apply,id_eq] using (cap _ ((facts i yes).2.1 j)).trans (le_abs_self C)
    · simp only [F,ite_eq_right yes,norm_zero,abs_nonneg]
  obtain ⟨g,limit,_⟩:=bounded_lipschitz_uniform_ultralimit D.l F lip bounds
  have cv:TendstoUniformly (fun i=>Z i ∘ f i) g (D.l:Filter ℕ):=by
    apply Metric.tendstoUniformly_iff.mpr
    intro η hp
    filter_upwards [event,Metric.tendstoUniformly_iff.mp limit η hp] with i yes near
    simpa only [F,ite_eq_left yes] using near
  have inK(u:unitInterval):g u∈K:=compact.isClosed.mem_of_tendsto (cv.tendsto_at u) (event.mono fun i yes=>(facts i yes).2.1 u)
  obtain ⟨i,yes,near⟩:=(event.and (Metric.tendstoUniformly_iff.mp cv (ε/2) (half_pos ep))).exists
  obtain ⟨u,low⟩:=(facts i yes).2.2.1
  obtain ⟨v,hi⟩:=(facts i yes).2.2.2
  have diff(j:unitInterval):|H (g j)-H (Z i (f i j))|<ε/2:=by
    change |inner ℝ n (g j)-inner ℝ n (Z i (f i j))|<ε/2
    rw [←inner_sub_right]
    exact (abs_real_inner_le_norm _ _).trans_lt (by rw [flat.1,one_mul,←dist_eq_norm];exact near j)
  have below:H (g u)<H z:=by linarith only [low,le_abs_self (H (g u)-H (Z i (f i u))),diff u,ep]
  have above:H z<H (g v):=by linarith only [hi,neg_le_abs (H (g v)-H (Z i (f i v))),diff v,ep]
  have hc:Continuous (fun j=>H (g j)):=continuous_const.inner g.continuous
  obtain ⟨j,eq⟩:=intermediate_value_univ u v hc (show H z∈Icc (H (g u)) (H (g v)) from ⟨below.le,above.le⟩)
  let _ : LocallyConnectedSpace unitInterval:=(isQuotientMap_projIcc (a:=(0:ℝ)) (b:=1) (h:=zero_le_one)).isCoinducing.locallyConnectedSpace
  obtain ⟨k,atZ⟩:=every_connected_uniform_limit_of_original_paths_at_a_first_merger_zoom_that_meets_and_leaves_a_singular_height_contains_that_exact_singularity D nz wh flat normal q tp tz f g ow cv z zs j v eq above.ne'
  exact out (atZ ▸ inK k)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.actual_rectifiable_paths_crossing_both_sides_of_a_secondary_singular_height_in_a_compact_window_avoiding_that_unique_singularity_have_unbounded_length
