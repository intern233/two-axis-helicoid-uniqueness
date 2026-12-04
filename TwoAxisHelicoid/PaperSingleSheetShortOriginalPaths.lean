import TwoAxisHelicoid.PaperSingleSheetIsolatedRegularPlaque
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology InnerProductSpace
open scoped Topology Manifold ContDiff RealInnerProductSpace

/-- At a genuine single-sheet point, any two original points close enough
to the point can be joined on the same original surface, in an arbitrarily
small ambient ball. The radius is uniform along the selected limit. -/
theorem actual_single_sheet_eventually_joins_nearby_original_points
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) {S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L) {x:E3} (hx:x∈L \ S)
    (regular:∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ y∈L,∀ V∈𝓝 y,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ y∉L,∃ V∈𝓝 y,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    (N:s.carrier→E3) (nc:Continuous N) (unit:∀ q,‖N q‖=1)
    (orth:∀ q v,⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v),N q⟫_ℝ=0)
    (single:¬HasDoubleNormalSheets s N a l S L x) (ε:ℝ) (ep:0<ε) :
    let X:=fun j (q:s.carrier)=>a j • coordinateToEuclidean (s.position q)
    ∃ η:ℝ,0<η ∧ η≤ε ∧ ∀ᶠ j in (l:Filter ℕ),∀ p q,dist (X j p) x<η → dist (X j q) x<η →
      JoinedIn ((X j) ⁻¹' ball x ε) p q := by
  let X:=fun j (q:s.carrier)=>a j • coordinateToEuclidean (s.position q)
  obtain ⟨Q,d,ρ,dp,dr,rp,_,_,covers,c,cp,chord⟩:=
    raw_no_double_sheets_isolates_one_compact_regular_plaque_with_chord_bound finer A hx regular hits outside N nc unit orth single
  let P:=coordinateToEuclidean ∘ Q.position
  have domain:closedBall (0:ℂ) d⊆ball 0 (1/4096):=closedBall_subset_ball dr
  have unif:= (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (isCompact_closedBall (0:ℂ) d)).mp
    ((coordinateToEuclidean.uniformContinuous.comp_tendstoLocallyUniformlyOn Q.values).mono domain)
  have poc:ContinuousAt P 0:=coordinateToEuclidean.continuous.continuousAt.comp
    (Q.analytic 0 (mem_ball_self (by norm_num))).continuousAt
  obtain ⟨v,vp,small⟩:=Metric.continuousAt_iff.mp poc (ε/2) (half_pos ep)
  let r:=min d v
  have rp':0<r:=lt_min dp vp
  let η:=min ρ (min (ε/2) (c*r/3))
  have pos:0<η:=lt_min rp (lt_min (half_pos ep) (div_pos (mul_pos cp rp') (by norm_num)))
  have er:η≤ρ:=min_le_left _ _
  have ee:η≤ε/2:=(min_le_right _ _).trans (min_le_left _ _)
  have ec:η≤c*r/3:=(min_le_right _ _).trans (min_le_right _ _)
  refine ⟨η,pos,by linarith,?_⟩
  filter_upwards [covers,Metric.tendstoUniformlyOn_iff.mp unif η pos] with j cov approx
  have close (z:ℂ) (hz:z∈closedBall 0 d):dist (P z) (X j (Q.parameter j z))<η:=by
    simpa only [P,X,Function.comp_apply,map_smul] using approx z hz
  have lift (p:s.carrier) (hp:dist (X j p) x<η):∃ z∈ball (0:ℂ) r,Q.parameter j z=p:=by
    obtain ⟨z,hz,eq⟩:=cov p (hp.trans_le er)
    have low:=chord z (ball_subset_closedBall hz) 0 (mem_closedBall_self dp.le)
    rw [Q.center] at low
    change c*dist z 0≤dist (P z) x at low
    have upper:=close z (ball_subset_closedBall hz)
    rw [eq] at upper
    have tri:=dist_triangle (P z) (X j p) x
    refine ⟨z,mem_ball.mpr ?_,eq⟩
    by_contra! bad
    have wrong:=mul_le_mul_of_nonneg_left bad cp.le
    linarith only [low,upper,tri,hp,ec,wrong,mul_pos cp rp']
  have subdisk:ball (0:ℂ) r⊆ball 0 d:=ball_subset_ball (min_le_left _ _)
  have scaled:Topology.IsEmbedding (fun p:s.carrier=>a j • s.position p):=
    (Homeomorph.smulOfNeZero (a j) (A.positive j).ne').isEmbedding.comp s.closedEmbedding.isEmbedding
  have cont:ContinuousOn (Q.parameter j) (ball 0 r):=scaled.continuousOn_iff.mpr
    (fun z hz=>(Q.differentiable j z (domain (ball_subset_closedBall (subdisk hz)))).continuousAt.continuousWithinAt)
  have inside:(Q.parameter j) '' ball (0:ℂ) r⊆((X j) ⁻¹' ball x ε):=by
    rintro _ ⟨z,hz,rfl⟩
    have h:=close z (ball_subset_closedBall (subdisk hz))
    have t:=small (show dist z 0<v from (mem_ball.mp hz).trans_le (min_le_right _ _))
    change dist (P z) (P 0)<ε/2 at t
    have h0:P 0=x:=Q.center
    rw [h0] at t
    exact mem_ball.mpr ((dist_triangle (X j (Q.parameter j z)) (P z) x).trans_lt (by
      rw [dist_comm (X j (Q.parameter j z))]
      linarith only [h,t,ee]))
  intro p q hp hq
  obtain ⟨z,hz,rfl⟩:=lift p hp
  obtain ⟨w,hw,rfl⟩:=lift q hq
  exact (((convex_ball (0:ℂ) r).isPathConnected ⟨0,mem_ball_self rp'⟩).joinedIn z hz w hw |>.map cont).mono inside
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.actual_single_sheet_eventually_joins_nearby_original_points
