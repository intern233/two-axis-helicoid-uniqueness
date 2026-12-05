import TwoAxisHelicoid.PaperAnyActualRawLimitWithAFlatPlaneNormalToTheCommonPerpendicularMissesItsEntirePuncturedThirdAxis
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function Complex InnerProductSpace Matrix
open scoped Topology RealInnerProductSpace ContDiff Matrix
/-- In the branch with a flat level perpendicular to the third axis in each
actual raw extraction, the original surface misses a fixed neighborhood of
each nonzero axial point after every sufficiently small rescaling. -/
theorem a_persistent_flat_third_axis_normal_gives_a_true_open_hole_at_every_small_physical_scale
    (s:PaperSurface)(horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position)
    (every:∀{a:ℕ→ℝ}{l:Ultrafilter ℕ} (_finer:(l:Filter ℕ)≤atTop) (_sh:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (_blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ n in atTop,∃q:s.carrier,a n • coordinateToEuclidean (s.position q)∈V ∧
      B<surfaceCurvatureScale (fun w=>a n • s.position w) q)
    (_reg:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ n in atTop,∀q:s.carrier,a n • coordinateToEuclidean (s.position q)∈V →
      surfaceCurvatureScale (fun w=>a n • s.position w) q≤B)
    (_hits:∀x∈L,∀V∈𝓝 x,∀ᶠ n in atTop,∃q:s.carrier,a n • coordinateToEuclidean (s.position q)∈V)
    (_outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀q:s.carrier,a i • coordinateToEuclidean (s.position q)∉V), ∃c:ℝ,IsFlatBlowdownPlane A e2 c)
    {t:ℝ}(tn:t≠0):∃δ>0,∀a:ℝ,0<a → a<δ → ∀p:s.carrier,
      δ≤dist (a • coordinateToEuclidean (s.position p)) (coordinateToEuclidean ![0,t,0]):=by
  by_contra! bad
  let d:=fun n:ℕ=>1/((n:ℝ)+1)
  have dp(n:ℕ):0<d n:=by dsimp [d];positivity
  choose a ap small p near using fun n:ℕ=>bad (d n) (dp n)
  have sh:Tendsto a atTop (𝓝 0):=squeeze_zero (fun i=>(ap i).le) (fun i=>(small i).le) tendsto_one_div_add_atTop_nhds_zero_nat
  let x:=coordinateToEuclidean ![0,t,0]
  have cent:Tendsto (fun i=>a i • coordinateToEuclidean (s.position (p i))) atTop (𝓝 x):=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _=>dist_nonneg) (fun i=>(near i).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  obtain ⟨k,S,L,l,inc,_,_,_,_,finer,blow,reg,hits,out,⟨A⟩,_⟩:=paper_raw_blowdown_regular_atlas s a ap sh
  have shrink:=sh.comp inc.tendsto_atTop
  obtain ⟨c,plane⟩:=every finer shrink A blow reg hits out
  have miss:=a_flat_level_with_third_axis_normal_excludes_all_nonzero_material_points_on_that_axis
    s horizontal vertical shrink finer A blow reg hits out plane tn
  obtain ⟨V,vn,away⟩:=out x miss
  obtain ⟨i,hit,empty⟩:=(((cent.comp inc.tendsto_atTop).eventually vn).and away).exists
  exact empty (p (k i)) hit
theorem a_persistent_flat_third_axis_normal_excludes_two_fixed_outgoing_cones_from_the_original_surface
    (s:PaperSurface)
    (horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position)
    (every:∀{a:ℕ→ℝ}{l:Ultrafilter ℕ} (_finer:(l:Filter ℕ)≤atTop) (_sh:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (_blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ n in atTop,∃q:s.carrier,a n • coordinateToEuclidean (s.position q)∈V ∧
      B<surfaceCurvatureScale (fun w=>a n • s.position w) q)
    (_reg:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ n in atTop,∀q:s.carrier,a n • coordinateToEuclidean (s.position q)∈V →
      surfaceCurvatureScale (fun w=>a n • s.position w) q≤B)
    (_hits:∀x∈L,∀V∈𝓝 x,∀ᶠ n in atTop,∃q:s.carrier,a n • coordinateToEuclidean (s.position q)∈V)
    (_outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀q:s.carrier,a i • coordinateToEuclidean (s.position q)∉V), ∃c:ℝ,IsFlatBlowdownPlane A e2 c):
    ∃δ>0,∃R>0,∀t:ℝ,R≤ |t| → ∀p:s.carrier,
      δ*|t|≤dist (coordinateToEuclidean (s.position p)) (coordinateToEuclidean ![0,t,0]):=by
  obtain ⟨u,up,bp⟩:=a_persistent_flat_third_axis_normal_gives_a_true_open_hole_at_every_small_physical_scale s horizontal vertical every one_ne_zero
  obtain ⟨v,vp,bn⟩:=a_persistent_flat_third_axis_normal_gives_a_true_open_hole_at_every_small_physical_scale s horizontal vertical every (show (-1:ℝ)≠0 by norm_num)
  let d:=min u v
  have dp:0<d:=lt_min up vp
  refine ⟨d,dp,2/d,by positivity,?_⟩
  intro t ht p
  by_contra! close
  have tp:0< |t|:=lt_of_lt_of_le (by positivity) ht
  have inv:0< |t|⁻¹:=inv_pos.mpr tp
  have small:|t|⁻¹<d:=by
    have h:2≤ |t| *d:=(div_le_iff₀ dp).mp ht
    rw [inv_lt_iff_one_lt_mul₀ tp];linarith
  have res:dist (|t|⁻¹ • coordinateToEuclidean (s.position p))
      (|t|⁻¹ • coordinateToEuclidean ![0,t,0])<d:=by
    rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos inv]
    calc
      _< |t|⁻¹*(d*|t|):=mul_lt_mul_of_pos_left close inv
      _=d:=by field_simp
  by_cases pos:0<t
  · have fixed:|t|⁻¹ • coordinateToEuclidean ![0,t,0]=coordinateToEuclidean ![0,1,0]:=by
      ext i
      fin_cases i <;> simp [coordinateToEuclidean,abs_of_pos pos,pos.ne']
    rw [fixed] at res
    exact (bp _ inv (small.trans_le (min_le_left _ _)) p).not_gt (res.trans_le (min_le_left _ _))
  · have neg:t<0:=lt_of_le_of_ne (le_of_not_gt pos) (fun h=>tp.ne' (by simp [h]))
    have fixed:|t|⁻¹ • coordinateToEuclidean ![0,t,0]=coordinateToEuclidean ![0,-1,0]:=by
      ext i
      fin_cases i <;> simp [coordinateToEuclidean,abs_of_neg neg,neg.ne]
    rw [fixed] at res
    exact (bn _ inv (small.trans_le (min_le_right _ _)) p).not_gt (res.trans_le (min_le_right _ _))
end TwoAxisHelicoid.Paper

#print axioms TwoAxisHelicoid.Paper.a_persistent_flat_third_axis_normal_gives_a_true_open_hole_at_every_small_physical_scale
#print axioms TwoAxisHelicoid.Paper.a_persistent_flat_third_axis_normal_excludes_two_fixed_outgoing_cones_from_the_original_surface
