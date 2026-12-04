import TwoAxisHelicoid.PaperUndoPatchDilation
import TwoAxisHelicoid.TwoAxisQuadraticDecayDichotomy

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped ContDiff Manifold Topology RealInnerProductSpace

private lemma surface_curvature_after_rescaling (s : PaperSurface) {c : ℝ} (hc : 0 < c) (p : s.carrier) :
    surfaceCurvatureScale (fun x => c • s.position x) p = surfaceCurvatureScale s.position p / c := by
  unfold surfaceCurvatureScale
  simpa only [sub_zero] using minimal_chart_curvature_scale_positive_dilation
    (s.regular_charts p) ((chartAt ℂ p).map_source (mem_chart_source ℂ p)) (s.minimal p) hc 0

/-- Outside the ball of normalized radius one half the quadratic
curvature decay bound supplies the same curvature bound for every
sufficiently far member of every blowdown sequence. -/
theorem quadratic_decay_bounds_all_scaled_outer_annuli (s:PaperSurface) {C R₀:ℝ} (cp:0<C)
    (quad:∀q:s.carrier,R₀≤‖coordinateToEuclidean (s.position q)‖→
      ‖coordinateToEuclidean (s.position q)‖*surfaceCurvatureScale s.position q≤C)
    (b:ℕ→ℝ) (bp:∀n,0<b n) (shrink:Tendsto b atTop (𝓝 0)) :
    ∀ᶠ n in atTop,∀q:s.carrier,(1:ℝ)/2≤‖b n • coordinateToEuclidean (s.position q)‖→
      surfaceCurvatureScale (fun w=>b n • s.position w) q≤2*C:=by
  have low:∀ᶠ n in atTop,b n*R₀<1/2:=(shrink.mul_const R₀).eventually (by
    rw [zero_mul];exact Iio_mem_nhds (show (0:ℝ)<1/2 by norm_num))
  filter_upwards [low] with n small q norm
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (bp n)] at norm
  have big:R₀≤‖coordinateToEuclidean (s.position q)‖:=by
    exact ((mul_lt_mul_iff_right₀ (bp n)).mp (small.trans_le norm)).le
  have pn:0<‖coordinateToEuclidean (s.position q)‖:=by
    by_contra! bad; have := mul_nonpos_of_nonneg_of_nonpos (bp n).le bad; linarith
  rw [surface_curvature_after_rescaling s (bp n) q,div_le_iff₀ (bp n)]
  by_contra! high
  have a:=mul_lt_mul_of_pos_left high pn
  have h:=mul_le_mul_of_nonneg_left norm (by positivity : 0≤2*C)
  nlinarith [quad q big]

/-- At every nonzero limit point the finite Gauss coordinates can be
chosen with physical speed proportional to its distance to the origin.
The constant is independent of both the point and its leaf. -/
theorem quadratic_decay_gives_actual_annular_scale_patch (s:PaperSurface) {C R₀:ℝ} (cp:0<C)
    (quad:∀q:s.carrier,R₀≤‖coordinateToEuclidean (s.position q)‖→
      ‖coordinateToEuclidean (s.position q)‖*surfaceCurvatureScale s.position q≤C)
    {a:ℕ→ℝ} (ap:∀n,0<a n) (shrinks:Tendsto a atTop (𝓝 0))
    {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) {L:Set E3}
    (hits:∀y∈L,∀V∈𝓝 y,∀ᶠ n in atTop,∃q:s.carrier,a n • coordinateToEuclidean (s.position q)∈V)
    (outside:∀y∉L,∃V∈𝓝 y,∀ᶠ n in atTop,∀q:s.carrier,a n • coordinateToEuclidean (s.position q)∉V) :
    ∃k:ℝ,0<k ∧ k≤1 ∧ ∀y∈L,y≠0 →
      ∃(Q:ActualRegularLimitPatch s a l L y)(g:ℂ→ℂ),
        AnalyticOnNhd ℂ g (ball 0 (1/4096)) ∧ (∀z∈ball 0 (1/4096),‖g z‖≤6) ∧
        ∀z∈ball 0 (1/4096),HasFDerivAt Q.position
          ((k*‖y‖) • nullRealDerivative (finiteGaussTriple (g z) 1)) z := by
  let k := (max 1 (max (2*C) (4/(1/2:ℝ))))⁻¹
  have kp:0<k:=inv_pos.mpr (zero_lt_one.trans_le (le_max_left _ _))
  refine ⟨k,kp,inv_le_one_of_one_le₀ (le_max_left _ _),?_⟩
  intro y yl yn
  let c:=‖y‖⁻¹
  have yp:0<‖y‖:=norm_pos_iff.mpr yn
  have pos:0<c:=inv_pos.mpr yp
  let b(n:ℕ):=c*a n
  have bp(n:ℕ):0<b n:=mul_pos pos (ap n)
  have slim:Tendsto b atTop (𝓝 0):=by simpa [b] using shrinks.const_mul c
  let x:=c • y
  have xn:‖x‖=1:=by rw [norm_smul,Real.norm_of_nonneg pos.le,inv_mul_cancel₀ yp.ne']
  obtain ⟨p,conv⟩:=local_set_hits_have_full_converging_selection
    (fun j t=>a j • coordinateToEuclidean (s.position t)) (hits y yl)
  have conv':Tendsto (fun n=>b n • coordinateToEuclidean (s.position (p n))) atTop (𝓝 x):=by
    simpa only [b,x,smul_smul] using (tendsto_const_nhds (x:=c)).smul conv
  have bound:=quadratic_decay_bounds_all_scaled_outer_annuli s cp quad b bp slim
  have localBound:∀ᶠ n in atTop,∀q:s.carrier,b n • coordinateToEuclidean (s.position q)∈ball x (1/2) →
     surfaceCurvatureScale (fun w=>b n • s.position w) q≤2*C:=by
    filter_upwards [bound] with n hn q hq
    apply hn q
    have tr:=norm_sub_norm_le x (b n • coordinateToEuclidean (s.position q))
    rw [xn,norm_sub_rev,←dist_eq_norm] at tr
    linarith [mem_ball.mp hq]
  obtain ⟨P,g,ag,gb,der⟩:=paper_uniform_scale_actual_bounded_gauss_patch s l finer b bp p conv'
    (1/2) (by norm_num) (Subset.rfl : ball x (1/2)⊆_) (2*C) localBound (L:=univ) (by simp)
  obtain ⟨Q,eq⟩:=actual_limit_patch_undo_positive_dilation finer pos P outside
  refine ⟨Q,g,ag,gb,?_⟩
  intro z hz
  rw [eq]
  have h:HasFDerivAt (fun v=>c⁻¹ • P.position v)
      (c⁻¹ • (k • nullRealDerivative (finiteGaussTriple (g z) 1))) z:=(der z hz).const_smul c⁻¹
  simpa only [c,inv_inv,smul_smul,mul_comm ‖y‖ k] using h
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.quadratic_decay_gives_actual_annular_scale_patch
