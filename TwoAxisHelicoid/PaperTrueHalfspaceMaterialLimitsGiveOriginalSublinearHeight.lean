import TwoAxisHelicoid.PaperMaterialDirectionsSeparateAlreadyOnOriginalSurface
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric
open scoped Topology RealInnerProductSpace
/-- A bad proportion of original height yields an actual noncentral bad
sample after extracting a unit spatial direction and a genuine raw atlas. -/
theorem absence_from_open_halfspace_in_all_raw_limits_bounds_original_positive_height
    (s:PaperSurface)(d:s.carrier→ℂ)(m:E3)(w:ℂ)
    (absent:∀(a:ℕ→ℝ),Tendsto a atTop (𝓝 0)→
      ∀{l:Ultrafilter ℕ},((l:Filter ℕ)≤atTop)→∀{P L:Set E3},(_A:BlowdownRegularAtlas s a l P L)→(0:E3)∈P→
      (∀z∈P,∀W∈𝓝 z,∀B:ℝ,∀ᶠ i in atTop,∃q:s.carrier,a i • coordinateToEuclidean (s.position q)∈W ∧ B<surfaceCurvatureScale (fun p=>a i • s.position p) q)→
      (∀z∉P,∃W∈𝓝 z,∃B:ℝ,∀ᶠ i in atTop,∀q:s.carrier,a i • coordinateToEuclidean (s.position q)∈W→surfaceCurvatureScale (fun p=>a i • s.position p) q≤B)→
      (∀z∈L,∀W∈𝓝 z,∀ᶠ i in atTop,∃q:s.carrier,a i • coordinateToEuclidean (s.position q)∈W)→
      (∀z∉L,∃W∈𝓝 z,∀ᶠ i in atTop,∀q:s.carrier,a i • coordinateToEuclidean (s.position q)∉W)→
      ∀x:E3,w∈materialLimitFiber l (fun i q=>a i • coordinateToEuclidean (s.position q)) d x → inner ℝ x m≤0):
    let X:=coordinateToEuclidean ∘ s.position
    ∀ε:ℝ,0<ε → ∃δ>0,∃R>0,∀q:s.carrier,R≤‖X q‖ → dist (d q) w<δ →
      inner ℝ (X q) m≤ε*‖X q‖:=by
  intro X ε ep
  by_contra! fail
  let e(i:ℕ):ℝ:=1/((i:ℝ)+1)
  have ep'(i:ℕ):0<e i:=by dsimp [e];positivity
  choose q far ang high using fun i:ℕ=>fail (e i) (ep' i) ((i:ℝ)+1) (by positivity)
  let a:=fun i=>‖X (q i)‖⁻¹
  let Y:=fun i=>a i • X (q i)
  have xn(i:ℕ):0<‖X (q i)‖:=lt_of_lt_of_le (by positivity:0<(i:ℝ)+1) (far i)
  have ap(i:ℕ):0<a i:=inv_pos.mpr (xn i)
  have sh:Tendsto a atTop (𝓝 0):=tendsto_inv_atTop_zero.comp (tendsto_atTop_mono
    (fun i=>(by linarith:(i:ℝ)≤(i:ℝ)+1).trans (far i)) tendsto_natCast_atTop_atTop)
  have md:Tendsto (fun i=>d (q i)) atTop (𝓝 w):=tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _=>dist_nonneg) (fun i=>(ang i).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  have sphere(i:ℕ):Y i∈Metric.sphere (0:E3) 1:=by
    rw [mem_sphere_zero_iff_norm];change ‖a i • X (q i)‖=1
    rw [norm_smul,Real.norm_of_nonneg (ap i).le];exact inv_mul_cancel₀ (xn i).ne'
  obtain ⟨x,_,k,inc,lim⟩:=(isCompact_sphere (0:E3) 1).tendsto_subseq sphere
  have lower(i:ℕ):ε≤ inner ℝ (Y i) m:=by
    change ε≤ inner ℝ (a i • X (q i)) m
    rw [real_inner_smul_left,show a i=‖X (q i)‖⁻¹ from rfl,inv_mul_eq_div]
    exact (le_div_iff₀ (xn i)).mpr (high i).le
  have pos:0< inner ℝ x m:=ep.trans_le (le_of_tendsto_of_tendsto tendsto_const_nhds
    (lim.inner tendsto_const_nhds) (.of_forall (fun n=>lower (k n))))
  obtain ⟨f,P,L,l,inc',_,_,origin,_,finer,blow,reg,hits,outside,⟨A⟩,_⟩:=paper_raw_blowdown_regular_atlas s (a ∘ k) (fun n=>ap _) (sh.comp inc.tendsto_atTop)
  apply pos.not_ge (absent ((a ∘ k) ∘ f) ((sh.comp inc.tendsto_atTop).comp inc'.tendsto_atTop) finer A origin blow reg hits outside x ?_)
  exact ⟨q ∘ k ∘ f,(lim.comp inc'.tendsto_atTop).mono_left finer,((md.comp inc.tendsto_atTop).comp inc'.tendsto_atTop).mono_left finer⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.absence_from_open_halfspace_in_all_raw_limits_bounds_original_positive_height
