import TwoAxisHelicoid.PaperUniformLeafGaussDisks
import TwoAxisHelicoid.PaperBoundaryLeafHarmonicDisk

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Filter Metric Topology Manifold InnerProductSpace
open scoped Topology Manifold ContDiff RealInnerProductSpace

/-- At every regular point of the closure of one specified leaf, that same
closure contains a genuine immersed harmonic disk through the point. -/
theorem BlowdownRegularAtlas.regular_leaf_closure_contains_harmonic_disk
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) {S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L) {x y:E3} (rx:x∈L\S)
    (cy:y∈closure (A.leaf x)) (ns:y∉S)
    (regular:∃ V∈𝓝 y,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,
      a j • coordinateToEuclidean (s.position p)∈V → surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ v∈L,∀ V∈𝓝 v,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ v∉L,∃ V∈𝓝 v,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V) :
    ∃ d>0,∃ Y:ℂ→E3,Y 0=y ∧ MapsTo Y (ball 0 d) (closure (A.leaf x)) ∧
      HarmonicOnNhd Y (ball 0 d) ∧ AnalyticOnNhd ℝ Y (ball 0 d) ∧
      ∀ z∈ball 0 d,Injective (fderiv ℝ Y z) := by
  obtain ⟨η,d,b,ep,dp,_,bp,disks⟩:=regular_leaf_patches_with_common_gauss_scale finer A ns regular hits outside
  obtain ⟨v,vin,towards⟩:=mem_closure_iff_seq_limit.mp cy
  obtain ⟨N,tail⟩:=eventually_atTop.mp (towards (ball_mem_nhds y ep))
  let q:=fun n:ℕ=>v (n+N)
  have conv:Tendsto q atTop (𝓝 y):=towards.comp (tendsto_add_atTop_nat N)
  have data(n:ℕ):=disks (q n) (A.leaf_subset_regular rx (vin (n+N))).1 (tail (n+N) (Nat.le_add_left _ _))
  choose Q G ag bg dg innerLeaf using data
  let F:=fun n z=>b⁻¹ • ((Q n).position z-(Q n).position 0)
  have der(n:ℕ)(z:ℂ)(hz:z∈ball 0 d):HasFDerivAt (F n) (nullRealDerivative (finiteGaussTriple (G n z) 1)) z:=by
    have h:=((dg n z hz).sub_const ((Q n).position 0)).const_smul b⁻¹
    rw [smul_smul,inv_mul_cancel₀ bp.ne',one_smul] at h
    exact h
  obtain ⟨g,X,_,_,_,_,zero,ax,hx,dx,cx,_⟩:=bounded_gauss_minimal_disk_limit l F G dp (by norm_num:0<(6:ℝ))
    (by intro i;simp [F]) ag bg der
  let W:=b • coordinateToEuclidean
  let Y:=fun z=>y+W (X z)
  have wi:Injective W:=by
    intro u v eq
    apply surfaceCartesianEquiv.symm.injective
    exact (smul_right_injective _ bp.ne') eq
  have original(n:ℕ)(z:ℂ):q n+W (F n z)=coordinateToEuclidean ((Q n).position z):=by
    change q n+b • coordinateToEuclidean (b⁻¹ • ((Q n).position z-(Q n).position 0))=_
    rw [map_smul,smul_smul,mul_inv_cancel₀ bp.ne',one_smul,map_sub,(Q n).center,add_sub_cancel]
  refine ⟨d,dp,Y,by simp [Y,zero],?_,?_,?_,?_⟩
  · intro z hz
    have converge:= (conv.mono_left finer).add ((W.continuous.tendsto (X z)).comp (cx.tendsto_at hz))
    apply isClosed_closure.mem_of_tendsto converge
    apply Eventually.of_forall
    intro i
    change q i+W (F i z) ∈ closure (A.leaf x)
    rw [original]
    apply subset_closure
    rcases A.leaf_eq_or_disjoint x (q i) with eq|disj
    · rw [eq]
      exact innerLeaf i z hz
    · exact (disj.le_bot ⟨vin _,A.mem_leaf_self _⟩).elim
  · intro z hz
    exact (harmonicAt_const y).add ((hx z hz).comp_CLM W)
  · intro z hz
    exact analyticAt_const.add (((W.analyticAt (x:=X z)).comp (ax z hz)))
  · intro z hz
    have hd:HasFDerivAt Y (W.comp (fderiv ℝ X z)) z:=(W.hasFDerivAt.comp z (ax z hz).differentiableAt.hasFDerivAt).const_add y
    rw [hd.fderiv]
    exact wi.comp (dx z hz).2.1
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.regular_leaf_closure_contains_harmonic_disk
