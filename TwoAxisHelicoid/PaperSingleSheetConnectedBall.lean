import TwoAxisHelicoid.PaperRawRegularUniformLeafDisks
import TwoAxisHelicoid.PaperSingleSheetApproximatingPatchCoverage

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Topology Metric Manifold InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- At any single regular blowdown point and for any prescribed ambient
ball, all original points sufficiently close to the center on blowdown
scale lie together in a preconnected subset of the inverse image of
that ball. The radius of the inner ball is independent of the index. -/
theorem blowdown_single_sheet_all_nearby_points_preconnected_in_given_ball
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) {S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L) {x:E3} (reg:x∈L \ S)
    (regular:∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ y∈L,∀ V∈𝓝 y,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ y∉L,∃ V∈𝓝 y,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    (N:s.carrier→E3) (nc:Continuous N) (unit:∀ p,‖N p‖=1)
    (orth:∀ q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    (single:¬HasDoubleNormalSheets s N a l S L x) {R:ℝ} (rpos:0<R) :
    ∃ ρ:ℝ,0<ρ ∧ ∀ᶠ j in (l:Filter ℕ),∃ W:Set s.carrier, IsPreconnected W ∧
      (∀ p:s.carrier,dist (a j • coordinateToEuclidean (s.position p)) x<ρ → p∈W) ∧
      (∀ p∈W,dist (a j • coordinateToEuclidean (s.position p)) x<R) := by
  obtain ⟨η,d,c,C,ep,dp,_,cp,Cp,localDisks⟩ :=
    raw_regular_leaves_have_uniform_embedded_closed_disks finer A reg.2 regular hits outside
  obtain ⟨Q,_,_,chord,_⟩ := localDisks x reg.1 (by rwa [dist_self])
  let d₀:=min d ((R/2)/C)
  have d₀p:0<d₀:=lt_min dp (div_pos (half_pos rpos) Cp)
  have room:C*d₀≤R/2:=by
    rw [mul_comm]
    exact (le_div_iff₀ Cp).mp (min_le_right _ _)
  have inD:closedBall (0:ℂ) d₀ ⊆ closedBall 0 d := closedBall_subset_closedBall (min_le_left _ _)
  have both(z:ℂ)(hz:z∈closedBall 0 d₀) :
      c*‖z‖≤dist (coordinateToEuclidean (Q.position z)) x ∧
      dist (coordinateToEuclidean (Q.position z)) x≤C*‖z‖ := by
    simpa only [dist_zero_right,Q.center] using chord z (inD hz) 0 (mem_closedBall_self dp.le)
  obtain ⟨r,ρ,rp,rr,domain,ρp,covers⟩ := actual_single_sheet_patch_eventually_covers_all_nearby_points
    finer A.positive reg Q N nc unit orth single d₀p cp (fun z hz=>(both z hz).1)
  let X(j:ℕ)(p:s.carrier):=a j • coordinateToEuclidean (s.position p)
  have uniform : TendstoUniformlyOn (fun j=>X j ∘ Q.parameter j) (coordinateToEuclidean ∘ Q.position)
      (l:Filter ℕ) (closedBall (0:ℂ) r) :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (isCompact_closedBall _ _)).mp
      ((coordinateToEuclidean.uniformContinuous.comp_tendstoLocallyUniformlyOn Q.values).mono (closedBall_subset_ball domain))
  refine ⟨ρ,ρp,?_⟩
  filter_upwards [covers,Metric.tendstoUniformlyOn_iff.mp uniform (R/2) (half_pos rpos)] with j cov close
  have emb:IsEmbedding (fun p:s.carrier=>a j • s.position p) :=
    (Homeomorph.smulOfNeZero (a j) (A.positive j).ne').isEmbedding.comp s.closedEmbedding.isEmbedding
  have cont:ContinuousOn (Q.parameter j) (ball 0 r) := emb.continuousOn_iff.mpr
    (fun z hz=>(Q.differentiable j z (ball_subset_ball domain.le hz)).continuousAt.continuousWithinAt)
  refine ⟨Q.parameter j '' ball (0:ℂ) r,(convex_ball _ _).isPreconnected.image _ cont,cov,?_⟩
  rintro p ⟨z,hz,rfl⟩
  have hdr:=mem_ball_zero_iff.mp hz
  have near:=close z (ball_subset_closedBall hz)
  have hd₀:‖z‖≤d₀:=hdr.le.trans rr
  have b:dist (coordinateToEuclidean (Q.position z)) x≤R/2:=
    ((both z (mem_closedBall_zero_iff.mpr hd₀)).2.trans (mul_le_mul_of_nonneg_left hd₀ Cp.le)).trans room
  apply lt_of_le_of_lt (dist_triangle _ (coordinateToEuclidean (Q.position z)) _)
  have delta:dist (X j (Q.parameter j z)) (coordinateToEuclidean (Q.position z))<R/2 := by
    simpa only [comp_apply,dist_comm] using near
  change dist (X j (Q.parameter j z)) (coordinateToEuclidean (Q.position z)) +
    dist (coordinateToEuclidean (Q.position z)) x < R
  linarith
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.blowdown_single_sheet_all_nearby_points_preconnected_in_given_ball
