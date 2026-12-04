import TwoAxisHelicoid.PaperPositiveNormalRaySingleLeaf
import TwoAxisHelicoid.PaperSingleLeafIntrinsicSimplyConnected
import TwoAxisHelicoid.PaperCoordinateOffPlaneSingleGeometry
import TwoAxisHelicoid.PaperNonflatSingleLeafFillsBoundary
import TwoAxisHelicoid.TwoAxisUnconditionalCM4

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- If one of the two original straight axes is perpendicular to the isolated
blowdown support plane, its entire positive ray lies on one specified nonflat
single leaf, invariant under the original half-turn around that axis. The leaf
is simply connected and accumulates on the entire plane. -/
theorem isolated_origin_normal_original_axis_determines_invariant_nonflat_single_leaf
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
    ∃ reg:m∈L \ S,(∀ t:ℝ,0<t → t • m ∈ A.leaf m) ∧
      (∀ y∈A.leaf m,0 < inner ℝ y m ∧ ¬HasDoubleNormalSheets s N a l S L y) ∧
      (¬∃ k:E3,‖k‖=1 ∧ ∀z∈A.leaf m,∀v∈A.tangentPlane z,inner ℝ (coordinateToEuclidean v) k=0) ∧
      (m=e1 → halfTurnX_E3 '' A.leaf m=A.leaf m) ∧ (m=e3 → halfTurnZ_E3 '' A.leaf m=A.leaf m) ∧
      ({y:E3|inner ℝ y m=0}⊆closure (A.leaf m)) ∧
      (∀y∈closure (A.leaf m),0 < inner ℝ y m → y∈A.leaf m) ∧
      (letI := A.intrinsicLeafTopology reg; SimplyConnectedSpace (IntrinsicBlowdownLeaf A m)) :=by
  obtain ⟨ax,az,lx,lz,_,sx,sz,_⟩:=paper_two_axis_blowdown_symmetry s horizontal vertical a A.positive blowup regular hits outside
  obtain ⟨_,_,eqX,eqZ⟩:=two_axis_blowdown_halfTurn_equivariance s horizontal vertical A lx lz sx sz
  have ray(t:ℝ):t • m∈L:=by
    rcases axis with rfl|rfl
    · apply ax
      refine ⟨t,?_⟩
      rw [e1,←map_smul]
      ext i
      fin_cases i <;> simp
    · apply az
      refine ⟨t,?_⟩
      rw [e3,←map_smul]
      ext i
      fin_cases i <;> simp
  have nm:m≠0:=fun h=>by have u:=flat.1;rw [h,norm_zero] at u;exact zero_ne_one u
  have reg:m∈L \ S:=⟨by simpa only [one_smul] using ray 1, fun hs=>nm (iso hs)⟩
  have e2(t:ℝ)(ht:t≠0):coordinateToEuclidean ![0,t,0]∉S:=fun hs=>ht (by
    have h:coordinateToEuclidean ![0,t,0]=0:=iso hs
    simpa [coordinateToEuclidean] using congrArg (fun z:E3=>z 1) h)
  obtain ⟨off,closed,_,_⟩:=OffPlaneGeometry.isolated_origin_flat_plane_excludes_off_plane_double_points
    paper_unconditional_one_sided_disk_estimate paper_unconditional_two_near_sheets_estimate
    s horizontal vertical nc unit orth a shrinks finer A iso e2 blowup regular hits outside flat
  have height:inner ℝ m m=1:=by rw [real_inner_self_eq_norm_sq,flat.1];norm_num
  have mp:0 < inner ℝ m m:=by rw [height];norm_num
  have side:=regular_leaf_strictly_above_flat_plane A flat reg mp
  have single(y:E3)(hy:y∈A.leaf m):¬HasDoubleNormalSheets s N a l S L y:=
    off y (A.leaf_subset_regular reg hy).1 (side y hy).ne'
  have closedSide(y:E3)(hy:y∈closure (A.leaf m))(hp:0 < inner ℝ y m):y∈A.leaf m:=by
    have eq:=closed m reg.1 mp
    exact ((eq.subset ⟨hy,hp⟩)).1
  obtain ⟨points,nonflat⟩:=A.single_normal_ray_on_strict_side_is_one_nonflat_leaf finer iso regular hits outside
    N nc unit orth m flat.1 (fun t _=>ray t) (fun t ht=>off _ (ray t) (by rw [real_inner_smul_left,height,mul_one];exact ht.ne')) side
  refine ⟨reg,points,fun y hy=>⟨side y hy,single y hy⟩,nonflat,?_,?_,?_,closedSide,?_⟩
  · rintro rfl
    rw [eqX]
    have fixed:halfTurnX_E3 e1=e1:=by rw [e1,halfTurnX_E3_coord];congr 1;ext i;fin_cases i <;> norm_num [halfTurnX]
    rw [fixed]
  · rintro rfl
    rw [eqZ]
    have fixed:halfTurnZ_E3 e3=e3:=by rw [e3,halfTurnZ_E3_coord];congr 1;ext i;fin_cases i <;> norm_num [halfTurnZ]
    rw [fixed]
  · exact A.nonflat_single_halfspace_leaf_accumulates_on_whole_plane finer iso reg regular hits outside N nc unit orth single m flat.1 side closedSide nonflat
  · exact A.one_sided_single_leaf_intrinsically_simply_connected finer reg regular hits outside N nc unit orth single A.positive shrinks m flat.1 side closedSide
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.isolated_origin_normal_original_axis_determines_invariant_nonflat_single_leaf
