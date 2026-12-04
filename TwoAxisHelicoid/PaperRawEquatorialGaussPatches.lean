import TwoAxisHelicoid.PaperRawEquatorialWedgeCurvature
import TwoAxisHelicoid.PaperUltrafilterBoundedGaussPatch
import TwoAxisHelicoid.PaperUndoPatchDilation
import TwoAxisHelicoid.PaperRawBlowdownAxisSelection

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology ContDiff RealInnerProductSpace

/-- Uniform actual Gauss coordinates in an angular neighborhood of an
isolated blowdown's flat plane, on the same original ultrafilter. -/
theorem raw_equatorial_angular_finite_gauss_patches
    (s:PaperSurface) {a:ℕ→ℝ} {l:Ultrafilter ℕ} {S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L) (finer:(l:Filter ℕ)≤atTop) (shrinks:Tendsto a atTop (𝓝 0))
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ j in atTop,∀p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ j in atTop,∃p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ j in atTop,∀p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    (iso:S⊆{0}):
    ∃δ k:ℝ,0<δ ∧ 0<k ∧ k≤1 ∧ ∀m:E3,IsFlatBlowdownPlane A m 0 →
      ∀y∈L,y≠0 → |inner ℝ y m|≤δ*‖y‖ →
      ∃(Q:ActualRegularLimitPatch s a l L y)(g:ℂ→ℂ),
        AnalyticOnNhd ℂ g (ball 0 (1/4096)) ∧ (∀z∈ball 0 (1/4096),‖g z‖≤6) ∧
        ∀z∈ball 0 (1/4096),HasFDerivAt Q.position
        ((k*‖y‖) • nullRealDerivative (finiteGaussTriple (g z) 1)) z :=by
  obtain ⟨δ,dp,_,all⟩:=raw_isolated_flat_plane_angular_curvature s A finer shrinks regular hits outside iso
  let k:ℝ:=(max 1 (max 32 (4/δ)))⁻¹
  refine ⟨δ,k,dp,inv_pos.mpr (zero_lt_one.trans_le (le_max_left _ _)),inv_le_one_of_one_le₀ (le_max_left _ _),?_⟩
  intro m flat y yl yn low
  let c:=‖y‖⁻¹
  let b(n:ℕ):=c*a n
  have py:0<‖y‖:=norm_pos_iff.mpr yn
  have cp:0<c:=inv_pos.mpr py
  have bp(n):0<b n:=mul_pos cp (A.positive n)
  obtain ⟨p,conv⟩:=local_set_hits_have_full_converging_selection
    (fun n q=>a n • coordinateToEuclidean (s.position q)) (hits y yl)
  have conv':Tendsto (fun n=>b n • coordinateToEuclidean (s.position (p n))) atTop (𝓝 (c • y)):=by
    simpa only [b,smul_smul] using (tendsto_const_nhds (x:=c)).smul conv
  have bound:∀ᶠ n in (l:Filter ℕ),∀q:s.carrier,
      b n • coordinateToEuclidean (s.position q)∈ball (c • y) δ →
      surfaceCurvatureScale (fun w=>b n • s.position w) q≤32:=by
    filter_upwards [all m flat y yn low] with n hn q hi
    change dist (b n • coordinateToEuclidean (s.position q)) (c • y)<δ at hi
    rw [show b n • coordinateToEuclidean (s.position q)=c • (a n • coordinateToEuclidean (s.position q)) by rw [smul_smul],
      dist_smul₀,Real.norm_of_nonneg cp.le] at hi
    have near:dist (a n • coordinateToEuclidean (s.position q)) y<δ*‖y‖:=by
      rw [show c=1/‖y‖ by simp [c],one_div,←div_eq_inv_mul] at hi
      exact (div_lt_iff₀ py).mp hi
    have old:=hn q near
    rw [surface_curvature_under_raw_dilation s (A.positive _) q] at old
    rw [surface_curvature_under_raw_dilation s (bp _) q,div_le_iff₀ (bp _)]
    have old' := (div_le_iff₀ (A.positive n)).mp old
    simpa only [b,c,div_eq_mul_inv,mul_assoc] using old'
  obtain ⟨P,g,ag,gb,der⟩:=ultrafilter_bounded_actual_gauss_patch s l finer b bp p conv' δ dp
    (Subset.rfl : ball (c • y) δ⊆_) 32 bound (L:=univ) (by simp)
  obtain ⟨Q,eq⟩:=actual_limit_patch_undo_positive_dilation finer cp P outside
  refine ⟨Q,g,ag,gb,?_⟩
  intro z hz
  rw [eq]
  have h:HasFDerivAt (fun v=>c⁻¹ • P.position v)
      (c⁻¹ • (k • nullRealDerivative (finiteGaussTriple (g z) 1))) z:=(der z hz).const_smul c⁻¹
  simpa only [c,inv_inv,smul_smul,mul_comm ‖y‖ k] using h
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_equatorial_angular_finite_gauss_patches
