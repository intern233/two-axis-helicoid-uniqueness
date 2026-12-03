import TwoAxisHelicoid.PaperNormalizedFlatGaussGerm
import TwoAxisHelicoid.PaperRegularAtlasGivenNormalPlane
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology InnerProductSpace
open scoped Topology Manifold ContDiff RealInnerProductSpace
noncomputable section

/-- On a single flat leaf, a scale-normalized actual patch is an affine
conformal map on its WHOLE parameter disk. Its Euclidean speed is bounded
below by half the scale multiplier. No neighboring leaf need be flat. -/
theorem actual_uniform_gauss_flat_chart_is_affine {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} {S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L) {x y n:E3} (hx:x∈L \ S) (hy:y∈A.leaf x) (un:‖n‖=1)
    (orth:∀ q∈A.leaf x,∀ v∈A.tangentPlane q,⟪coordinateToEuclidean v,n⟫_ℝ=0)
    (Q:ActualRegularLimitPatch s a l L y) {g:ℂ→ℂ} {b:ℝ} (bp:0<b)
    (ag:AnalyticOnNhd ℂ g (ball 0 (1/4096)))
    (der:∀ z∈ball 0 (1/4096),HasFDerivAt Q.position (b • nullRealDerivative (finiteGaussTriple (g z) 1)) z) :
    ∃ (T:ℂ →L[ℝ] E3) (c:ℝ),b/2≤c ∧
      (∀ u:ℂ, ‖T u‖=c*‖u‖) ∧
      (∀ v:E3,⟪v,n⟫_ℝ=0 → ∃ u:ℂ,T u=v) ∧
      ∀ z∈ball 0 (1/4096),coordinateToEuclidean (Q.position z)=y+T z := by
  obtain ⟨r,rp,rd,_,leaf⟩:=A.leaf_contains_patch_nbhd hx hy Q
  have near:∀ᶠ z in 𝓝 (0:ℂ),∀ v:ℂ,⟪coordinateToEuclidean (nullRealDerivative (finiteGaussTriple (g z) 1) v),n⟫_ℝ=0 := by
    filter_upwards [Metric.ball_mem_nhds 0 rp] with z hz
    intro v
    have qleaf:=(leaf z hz).1
    have reg:=A.leaf_subset_regular hx qleaf
    have hzD:=ball_subset_ball rd hz
    have eq:=A.tangentPlane_eq_of_patch reg Q hzD rfl
    have h:=orth _ qleaf _ (eq ▸ (show fderiv ℝ Q.position z v∈(fderiv ℝ Q.position z).range from ⟨v,rfl⟩))
    rw [(der z hzD).fderiv,_root_.smul_apply,map_smul,real_inner_smul_left] at h
    exact (mul_eq_zero.mp h).resolve_left bp.ne'
  have gc:=analytic_normalized_gauss_constant_of_flat_germ (by norm_num:0<(1/4096:ℝ)) ag un near
  let D:=b • nullRealDerivative (finiteGaussTriple (g 0) 1)
  let T:=coordinateToEuclidean.comp D
  let c:=b*((1+normSq (g 0))/2)
  have data (z:ℂ) (hz:z∈ball 0 (1/4096)) : HasFDerivAt Q.position D z := by
    have dh:=der z hz
    rw [gc hz] at dh
    exact dh
  have affine (z:ℂ) : HasFDerivAt (fun u=>Q.position 0+D u) D z := D.hasFDerivAt.const_add _
  have z0:(0:ℂ)∈ball 0 (1/4096):=mem_ball_self (by norm_num)
  have eq:EqOn Q.position (fun u=>Q.position 0+D u) (ball 0 (1/4096)) := by
    apply isOpen_ball.eqOn_of_fderiv_eq (convex_ball _ _).isPreconnected
      (fun z hz=>(data z hz).differentiableAt.differentiableWithinAt)
      (fun z _=>(affine z).differentiableAt.differentiableWithinAt)
      (fun z hz=>(data z hz).fderiv.trans (affine z).fderiv.symm) z0
    simp
  refine ⟨T,c,?_,?_,?_,?_⟩
  · dsimp [c];nlinarith [mul_nonneg bp.le (Complex.normSq_nonneg (g 0))]
  · intro u
    change ‖coordinateToEuclidean (b • nullRealDerivative (finiteGaussTriple (g 0) 1) u)‖=c*‖u‖
    rw [map_smul,norm_smul,Real.norm_of_nonneg bp.le,finite_gauss_differential_speed]
    dsimp [c];ring
  · intro v per
    have reg:=A.leaf_subset_regular hx hy
    have tan:surfaceCartesianEquiv v∈A.tangentPlane y:=
      (regular_atlas_tangent_iff_orthogonal_to_given_normal A reg un (orth y hy) _).mpr
        (by simpa only [surfaceEuclidean_toCartesian] using per)
    rw [←A.tangentPlane_eq_of_patch reg Q z0 Q.center,(data 0 z0).fderiv] at tan
    obtain ⟨u,hu⟩:=tan
    exact ⟨u,(congrArg coordinateToEuclidean hu).trans (surfaceEuclidean_toCartesian _)⟩
  · intro z hz
    rw [eq hz,map_add,Q.center]
    rfl
end
end TwoAxisHelicoid.Paper
