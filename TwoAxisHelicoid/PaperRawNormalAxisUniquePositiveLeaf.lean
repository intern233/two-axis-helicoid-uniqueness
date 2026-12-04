import TwoAxisHelicoid.PaperClopenLeavesMorreyExhaustion
import TwoAxisHelicoid.PaperIsolatedRawNormalAxisLeaf
import TwoAxisHelicoid.PaperExhaustingPhysicalLimitMinimality
import TwoAxisHelicoid.PaperRawPhysicalLimitRadialCompleteness

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Manifold Topology Bundle DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- For a coordinate support plane perpendicular to an original axis, its
positive halfspace contains precisely the nonflat leaf through the positive
normal ray. No other leaf, of any topology or multiplicity, can lie there. -/
theorem raw_isolated_normal_original_axis_has_exactly_one_positive_leaf
    (s:PaperSurface) (horizontal:∀ t:ℝ, (![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀ t:ℝ, (![0,0,t]:Fin 3→ℝ)∈range s.position)
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    (shrinks:Tendsto a atTop (𝓝 0)) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L) (iso:S⊆{0})
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular:∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ x∈L,∀ V∈𝓝 x,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ x∉L,∃ V∈𝓝 x,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    (N:s.carrier→E3) (nc:Continuous N) (unit:∀ q,‖N q‖=1)
    (orth:∀ q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    (m:E3) (axis:m=e1 ∨ m=e3) (flat:IsFlatBlowdownPlane A m 0) :
    L ∩ {v:E3|0 < inner ℝ v m}=A.leaf m :=by
  obtain ⟨reg,ray,side,_,_,_,full,closed,_⟩:=
    isolated_origin_normal_original_axis_determines_invariant_nonflat_single_leaf s horizontal vertical
      finer shrinks A iso blowup regular hits outside N nc unit orth m axis flat
  have um:=flat.1
  have ht(t:ℝ):inner ℝ (t • m) m=t:=by rw [real_inner_smul_left,real_inner_self_eq_norm_sq,um];ring
  have heights(t:ℝ)(tp:0<t):∃ y∈A.leaf m,inner ℝ y m=t:=⟨_,ray t tp,ht t⟩
  have openLeaf(y:E3)(hy:y∈A.leaf m):y∉closure (L\A.leaf m):=by
    have yr:=A.leaf_subset_regular reg hy
    have eq:A.leaf y=A.leaf m:=(A.leaf_eq_or_disjoint _ _).resolve_right
      (fun d=>Set.disjoint_left.mp d (A.mem_leaf_self y) hy)
    intro h
    exact (side y hy).2 (accumulating_leaves_force_actual_double_normal_sheets finer A yr
      (regular _ yr.2) hits N nc unit orth (eq ▸ h))
  refine Set.Subset.antisymm ?_ (show A.leaf m ⊆ L ∩ {v:E3|0 < inner ℝ v m} from fun y hy => ⟨(A.leaf_subset_regular reg hy).1,(side y hy).1⟩)
  intro w hw
  by_contra miss
  let F:=L\A.leaf m
  have wf:w∈F:=⟨hw.1,miss⟩
  have fc(y:E3)(_hp:0 < inner ℝ y m)(hc:y∈closure F):y∈F:=
    ⟨(closure_minimal sdiff_subset A.closedL) hc,fun inleaf=>openLeaf y inleaf hc⟩
  have fo(y:E3)(hp:0 < inner ℝ y m)(hy:y∈F):y∉closure (L\F):=by
    intro hc
    apply hy.2 (closed y (closure_mono (s:=L\F) (t:=A.leaf m) (by
      rintro v ⟨vl,vf⟩
      by_contra fail
      exact vf ⟨vl,fail⟩) hc) hp)
  obtain ⟨t,r,tp,_,rt,fit⟩:=compact_strict_halfspace_subset_ball_on_normal_ray
    (isCompact_singleton (x:=w)) (singleton_nonempty w) um (fun y hy=>by
      have eq:y=w:=hy
      exact eq ▸ hw.2)
  have inray:=ray t tp
  have dx:dist (t • m) w < inner ℝ (t • m) m:=by
    rw [ht,dist_comm]
    exact (show dist w (t • m)<r from fit (mem_singleton w)).trans rt
  obtain ⟨C,Y,p,kc,inside,anchor,avoid,escape⟩:=
    distinct_support_portions_produce_exhausting_physical_separators s finer A.positive shrinks hits outside
      sdiff_subset m um fc fo wf (A.leaf_subset_regular reg inray).1 (fun h=>h.2 inray) dx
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
  obtain ⟨rad,complete,form⟩ := A.pointed_physical_separator_limit_has_complete_radial_metric
    finer reg iso regular hits outside N nc unit orth m um side full Y p kc inside anchor avoid escape sw pos low jets g first
  have minimal := exhausting_physical_stable_limit_is_minimal (l:Filter ℕ) hT Y esc p kc ci anchor sw jets
  refine A.no_complete_plane_parameter_separator reg um heights sw im minimal
    (fun z => by simpa only [T,innerSL_apply_apply,real_inner_comm m] using pos z) g rad first form complete stable limit ?_ ?_
  · intro R rp
    obtain ⟨d,_,est⟩ := (exhausting_physical_disks_have_all_exponential_bounds (l:Filter ℕ) hT Y esc p kc ci anchor rp).1
    exact est.mono (fun j hj z hz => (hj z hz).1.continuousAt.continuousWithinAt)
  · exact avoid.mono (fun j hj z => hj _ (framedExpMap (Y j).heightMetric (p j) z).2)

/-- The entire isolated blowdown has exactly three pieces. The support plane
lies between a pair of coordinate-axis leaves exchanged by the third half-turn. -/
theorem raw_isolated_normal_original_axis_full_support_decomposition
    (s:PaperSurface) (horizontal:∀ t:ℝ, (![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀ t:ℝ, (![0,0,t]:Fin 3→ℝ)∈range s.position)
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    (shrinks:Tendsto a atTop (𝓝 0)) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L) (iso:S⊆{0})
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular:∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ x∈L,∀ V∈𝓝 x,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ x∉L,∃ V∈𝓝 x,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    (N:s.carrier→E3) (nc:Continuous N) (unit:∀ q,‖N q‖=1)
    (orth:∀ q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    (m:E3) (axis:m=e1 ∨ m=e3) (flat:IsFlatBlowdownPlane A m 0) :
    L ∩ {v:E3|inner ℝ v m < 0}=A.leaf (-m) ∧
    halfTurnY_E3 '' A.leaf m=A.leaf (-m) ∧
    L=({v:E3|inner ℝ v m=0}∪A.leaf m)∪A.leaf (-m) :=by
  have above:=raw_isolated_normal_original_axis_has_exactly_one_positive_leaf s horizontal vertical
    finer shrinks A iso blowup regular hits outside N nc unit orth m axis flat
  obtain ⟨_,_,lx,lz,ly,sx,sz,_⟩:=paper_two_axis_blowdown_symmetry s horizontal vertical a A.positive blowup regular hits outside
  obtain ⟨_,_,eqX,eqZ⟩:=two_axis_blowdown_halfTurn_equivariance s horizontal vertical A lx lz sx sz
  have rev:halfTurnY_E3 m= -m:=by
    rcases axis with rfl|rfl
    · rw [e1,halfTurnY_E3_coord,←map_neg]
      congr 1
      ext i
      fin_cases i <;> norm_num [halfTurnY]
    · rw [e3,halfTurnY_E3_coord,←map_neg]
      congr 1
      ext i
      fin_cases i <;> norm_num [halfTurnY]
  have flip(v:E3):inner ℝ (halfTurnY_E3 v) m= -inner ℝ v m:=by
    have h:=halfTurnY_E3.inner_map_map v m
    rw [rev,inner_neg_right] at h
    linarith
  have moved:halfTurnY_E3 '' A.leaf m=A.leaf (-m):=by
    rw [←rev,←halfTurnX_comp_halfTurnZ_E3,←eqX,←eqZ,image_image]
    exact image_congr fun z _=>(halfTurnX_comp_halfTurnZ_E3 z).symm
  have twice(v:E3):halfTurnY_E3 (halfTurnY_E3 v)=v:=by
    exact halfTurnY_E3_involutive v
  have below:L ∩ {v:E3|inner ℝ v m<0}=A.leaf (-m):=by
    rw [←moved]
    ext v
    constructor
    · rintro ⟨vl,vn⟩
      refine ⟨halfTurnY_E3 v,?_,twice v⟩
      rw [←above]
      refine ⟨(ly v).mpr vl,?_⟩
      change 0 < inner ℝ (halfTurnY_E3 v) m
      rw [flip]
      exact neg_pos.mpr vn
    · rintro ⟨w,wh,rfl⟩
      rw [←above] at wh
      refine ⟨(ly w).mpr wh.1,?_⟩
      change inner ℝ (halfTurnY_E3 w) m<0
      rw [flip]
      exact neg_neg_of_pos wh.2
  refine ⟨below,moved,?_⟩
  rw [←above,←below]
  ext v
  constructor
  · intro hv
    rcases lt_trichotomy (inner ℝ v m) 0 with h|h|h
    · exact Or.inr ⟨hv,h⟩
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨hv,h⟩)
  · rintro ((h|h)|h)
    · exact flat.2.1 h
    · exact h.1
    · exact h.1

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_isolated_normal_original_axis_has_exactly_one_positive_leaf

#print axioms TwoAxisHelicoid.Paper.raw_isolated_normal_original_axis_full_support_decomposition
