import TwoAxisHelicoid.PaperNormalizedFlatLeafChartAffine
import TwoAxisHelicoid.PaperUniformScaleActualGaussPatch
import TwoAxisHelicoid.PaperParallelLeafClosure
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology InnerProductSpace
open scoped Topology Manifold ContDiff RealInnerProductSpace
noncomputable section

/-- A single flat regular leaf has no boundary at regular points of
its supporting plane. Neighboring leaves may be curved. Uniform physical
curvature on a ball gives the same normalized parameter scale about
all nearby centers. -/
theorem raw_single_flat_leaf_closed_away_from_singular {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ}
    (finer:(l:Filter ℕ)≤atTop) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (regular:∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,
      a j • coordinateToEuclidean (s.position p)∈V → surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ x∈L,∀ V∈𝓝 x,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ x∉L,∃ V∈𝓝 x,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    {x n:E3} (hx:x∈L \ S) (hn:‖n‖=1) (orth:∀ z∈A.leaf x,∀ v∈A.tangentPlane z,⟪coordinateToEuclidean v,n⟫_ℝ=0)
    {y:E3} (cl:y∈closure (A.leaf x)) (notS:y∉S) (plane:⟪y,n⟫_ℝ=⟪x,n⟫_ℝ) : y∈A.leaf x := by
  obtain ⟨V,near,B,bounded⟩:=regular y notS
  obtain ⟨R,Rp,inside⟩:=Metric.mem_nhds_iff.mp (inter_mem near (A.closedS.isOpen_compl.mem_nhds notS))
  let r:=R/2
  have rp:0<r:=half_pos Rp
  let μ:=max 1 (max B (4/r))
  let b:=μ⁻¹
  have bp:0<b:=inv_pos.mpr (zero_lt_one.trans_le (le_max_left _ _))
  let δ:=min (R/4) ((b/2)*(1/4096))
  have dp:0<δ:=lt_min (by positivity) (by positivity)
  obtain ⟨q,nearq,qleaf⟩:= (_root_.mem_closure_iff.mp cl) (ball y δ) isOpen_ball (mem_ball_self dp)
  have q0:dist q y<R/4:=(mem_ball.mp nearq).trans_le (min_le_left _ _)
  have q1:dist q y<(b/2)*(1/4096):=(mem_ball.mp nearq).trans_le (min_le_right _ _)
  have qr:=A.leaf_subset_regular hx qleaf
  have qdisk:ball q r⊆V := by
    intro v hv
    apply (inside ?_).1
    apply mem_ball.mpr
    have :=dist_triangle v q y
    have h:dist v q<R/2:=mem_ball.mp hv
    linarith
  obtain ⟨p,conv⟩:=local_set_hits_have_full_converging_selection
    (fun j t=>a j • coordinateToEuclidean (s.position t)) (hits q qr.1)
  obtain ⟨Q,g,ag,dg⟩:=paper_uniform_scale_actual_gauss_patch s l finer a A.positive p conv r rp qdisk B bounded outside
  obtain ⟨T,c,cmin,speed,onto,affine⟩:=actual_uniform_gauss_flat_chart_is_affine A hx qleaf hn orth Q bp ag dg
  have cp:0<c:=(half_pos bp).trans_le cmin
  have level:=A.leaf_contained_in_plane_of_constant_normal x n orth q qleaf
  obtain ⟨u,atU⟩:=onto (y-q) (by rw [inner_sub_left,plane,level,sub_self])
  have speedU:c*‖u‖=dist q y:=by rw [←speed u,atU,←dist_eq_norm,dist_comm]
  let d:=min (1/4096:ℝ) ((R/2)/c)
  have dpos:0<d:=lt_min (by norm_num) (div_pos rp cp)
  have ud:u∈ball 0 d := by
    apply mem_ball_zero_iff.mpr
    apply lt_min
    · apply (mul_lt_mul_iff_right₀ cp).mp
      rw [speedU]
      exact q1.trans_le (mul_le_mul_of_nonneg_right cmin (by norm_num))
    · apply (lt_div_iff₀ cp).mpr
      rw [mul_comm,speedU]
      linarith
  have sub:ball (0:ℂ) d⊆ball 0 (1/4096):=ball_subset_ball (min_le_left _ _)
  have stay (z:ℂ) (hz:z∈ball 0 d) : coordinateToEuclidean (Q.position z)∈L \ S := by
    refine ⟨Q.in_limit z (sub hz),?_⟩
    apply (inside ?_).2
    apply mem_ball.mpr
    rw [affine z (sub hz)]
    have tz:‖T z‖<R/2 := by
      rw [speed]
      have h:‖z‖<(R/2)/c:=(mem_ball_zero_iff.mp hz).trans_le (min_le_right _ _)
      have :=(lt_div_iff₀ cp).mp h
      linarith only [this,mul_comm c ‖z‖]
    have distq:dist (q+T z) q=‖T z‖:=by simp [dist_eq_norm]
    linarith [dist_triangle (q+T z) q y]
  have member:=A.leaf_patch_connected_stays_in_leaf qleaf Q isOpen_ball (convex_ball _ _).isPreconnected
    (mem_ball_self dpos) sub stay u ud
  rwa [affine u (sub ud),atU,add_sub_cancel] at member

/-- An individually flat leaf fills its supporting affine plane up to
the singular set, provided the punctured plane is connected. -/
theorem raw_single_flat_leaf_fills_plane_of_preconnected {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ}
    (finer:(l:Filter ℕ)≤atTop) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (regular:∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,
      a j • coordinateToEuclidean (s.position p)∈V → surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ x∈L,∀ V∈𝓝 x,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ x∉L,∃ V∈𝓝 x,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    {x n:E3} (hx:x∈L \ S) (hn:‖n‖=1) (orth:∀ z∈A.leaf x,∀ v∈A.tangentPlane z,⟪coordinateToEuclidean v,n⟫_ℝ=0)
    (connected:IsPreconnected ({y:E3|⟪y,n⟫_ℝ=⟪x,n⟫_ℝ} \ S)) :
    A.leaf x={y:E3|⟪y,n⟫_ℝ=⟪x,n⟫_ℝ} \ S := by
  apply A.leaf_eq_plane_sdiff_singular_of_closed hx hn orth connected
  refine ⟨closure (A.leaf x),isClosed_closure,?_⟩
  apply Subset.antisymm
  · intro y hy;exact ⟨subset_closure hy,A.leaf_contained_in_plane_of_constant_normal x n orth y hy,(A.leaf_subset_regular hx hy).2⟩
  · rintro y ⟨cl,plane,ns⟩
    exact raw_single_flat_leaf_closed_away_from_singular finer A regular hits outside hx hn orth cl ns plane
end
end TwoAxisHelicoid.Paper
