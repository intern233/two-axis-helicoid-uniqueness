import TwoAxisHelicoid.PaperClopenLeavesMorreyExhaustion
import TwoAxisHelicoid.PaperIsolatedRawNormalAxisLeaf
import TwoAxisHelicoid.PaperExhaustingPhysicalLimitMinimality
import TwoAxisHelicoid.PaperSeparatorLimitCompleteAboveRegularPuncturedPlane
import TwoAxisHelicoid.PaperStableLimitCannotMissPhysicalNormalAxis

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Manifold Topology Bundle DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- A single leaf, closed on the entire open positive side, accumulating
on the whole central plane, must meet the true positive ray. Arbitrary
other singularities may occur away from the punctured central plane. -/
theorem closed_positive_single_leaf_above_regular_equator_meets_true_normal_axis
    (s:PaperSurface){a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    (shrinks:Tendsto a atTop (𝓝 0)) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (regular:∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ x∈L,∀ V∈𝓝 x,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ x∉L,∃ V∈𝓝 x,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    (N:s.carrier→E3) (nc:Continuous N) (unit:∀ q,‖N q‖=1)
    (orth:∀ q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    {m:E3}(um:‖m‖=1)(central:∀y∈S,inner ℝ y m=0→y=0)
    (axis:∀i:ℕ,∀t:ℝ,t • m∈range (fun q:s.carrier=>a i • coordinateToEuclidean (s.position q)))
    {x:E3}(reg:x∈L\S)(side:∀y∈A.leaf x,0< inner ℝ y m ∧ ¬HasDoubleNormalSheets s N a l S L y)
    (full:{y:E3|inner ℝ y m=0}⊆closure (A.leaf x))
    (closed:∀y:E3,0< inner ℝ y m→y∈closure (A.leaf x)→y∈A.leaf x):
    ∃t:ℝ,0<t ∧ t • m∈A.leaf x:=by
  by_contra! miss
  have xx:=A.mem_leaf_self x
  have xp:0< inner ℝ x m:=(side x xx).1
  have sep(y:E3)(_yp:0< inner ℝ y m)(hy:y∈A.leaf x):y∉closure (L\A.leaf x):=by
    intro acc
    have yr:=A.leaf_subset_regular reg hy
    have eq:A.leaf y=A.leaf x:=(A.leaf_eq_or_disjoint y x).resolve_right fun dis=>Set.disjoint_left.mp dis (A.mem_leaf_self _) hy
    exact (side y hy).2 (accumulating_leaves_force_actual_double_normal_sheets finer A yr (regular y yr.2) hits N nc unit orth (eq.symm ▸ acc))
  have ray(t:ℝ):t • m∈L:=by
    by_contra bad
    obtain ⟨V,nv,skip⟩:=outside _ bad
    obtain ⟨i,avoid⟩:=skip.exists
    obtain ⟨p,eq⟩:=axis i t
    apply avoid p
    change a i • coordinateToEuclidean (s.position p)=t • m at eq
    rw [eq]
    exact mem_of_mem_nhds nv
  obtain ⟨t,r,tp,_,rt,fit⟩:=compact_strict_halfspace_subset_ball_on_normal_ray
    (isCompact_singleton (x:=x)) (singleton_nonempty x) um (fun y hy=>by have e:y=x:=hy;exact e ▸ xp)
  have dx:dist (t • m) x < inner ℝ (t • m) m:=by
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq,um,one_pow,mul_one,dist_comm]
    exact (show dist x (t • m)<r from fit (mem_singleton x)).trans rt
  obtain ⟨C,Y,p,kc,inside,anchor,avoid,escape⟩:=distinct_support_portions_produce_exhausting_physical_separators s
    finer A.positive shrinks hits outside (fun y hy=>(A.leaf_subset_regular reg hy).1) m um closed sep xx (ray t) (miss t tp) dx
  have ne : C.Nonempty := ⟨_,anchor 0⟩
  let T := innerSL ℝ m
  have hT : ‖T‖ ≤ 1 := by
    apply ((innerSL ℝ).le_opNorm m).trans
    rw [um,mul_one]
    exact norm_innerSL_le ℝ
  have ci : C⊆{y:E3|0<T y} := by
    simpa only [T,innerSL_apply_apply,real_inner_comm m] using inside
  have esc (K:Set E3) (hk:IsCompact K) (hi:K⊆{y:E3|0<T y}) := escape K hk (by
    simpa only [T,innerSL_apply_apply,real_inner_comm m] using hi)
  obtain ⟨W,sw,limit,jets,pos,im,g,first,stable⟩ :=
    exhausting_physical_disks_have_smooth_stable_immersion_limit l hT Y esc p kc ci anchor
  have low := exhausting_physical_limit_height_speed_lower (l:Filter ℕ) hT Y esc p kc ci anchor jets
  obtain ⟨rad,complete,form⟩ := A.pointed_separator_limit_radial_complete_above_regular_punctured_plane
    finer reg regular hits outside N nc unit orth m um central side full Y p kc inside anchor avoid escape sw pos low jets g first
  have minimal := exhausting_physical_stable_limit_is_minimal (l:Filter ℕ) hT Y esc p kc ci anchor sw jets
  refine no_complete_stable_separator_disjoint_from_true_normal_axis um sw im minimal
    (fun z => by simpa only [T,innerSL_apply_apply,real_inner_comm m] using pos z) g rad first form complete stable limit ?_ ?_
  · intro R rp
    obtain ⟨d,_,est⟩ := (exhausting_physical_disks_have_all_exponential_bounds (l:Filter ℕ) hT Y esc p kc ci anchor rp).1
    exact est.mono (fun j hj z hz => (hj z hz).1.continuousAt.continuousWithinAt)
  · filter_upwards [avoid] with j hj z t eq
    apply hj _ (framedExpMap (Y j).heightMetric (p j) z).2
    change (Y j).inExponentialCoordinates (p j) z∈_
    rw [eq]
    exact axis j t
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.closed_positive_single_leaf_above_regular_equator_meets_true_normal_axis
