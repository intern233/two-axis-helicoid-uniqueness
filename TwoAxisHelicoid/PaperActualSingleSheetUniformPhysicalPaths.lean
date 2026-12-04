import TwoAxisHelicoid.PaperOriginalPlaqueUniformLipschitz
import Mathlib.Analysis.Normed.Affine.AddTorsor
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology InnerProductSpace
open scoped Topology Manifold ContDiff RealInnerProductSpace NNReal

/-- At a single-sheet blowdown point all nearby original physical
points are joined inside the chosen ball by a path whose Lipschitz
constant is uniform over all sufficiently large original indices. -/
theorem actual_single_sheet_original_uniform_lipschitz_paths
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
    ∃ (η:ℝ)(K:ℝ≥0),0<η ∧ η≤ε ∧ ∀ᶠ j in (l:Filter ℕ),∀ p q,dist (X j p) x<η → dist (X j q) x<η →
      ∃Γ:unitInterval→E3,LipschitzWith K Γ ∧ Γ 0=X j p ∧ Γ 1=X j q ∧ ∀t,Γ t∈range (X j) ∩ ball x ε := by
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
  obtain ⟨K,event⟩:=Q.original_uniform_physical_lipschitz dr
  let D:ℝ≥0:=⟨2*r,by positivity⟩
  refine ⟨η,K*D,pos,by linarith,?_⟩
  filter_upwards [covers,Metric.tendstoUniformlyOn_iff.mp unif η pos,event] with j cov approx lip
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
  let line(t:unitInterval):=AffineMap.lineMap z w (t:ℝ)
  have dome(t:unitInterval):line t∈ball 0 r:=(convex_ball (0:ℂ) r).lineMap_mem hz hw t.property
  have sep:dist z w≤(D:ℝ):=by
    change dist z w≤2*r
    have b:=dist_triangle z 0 w
    rw [dist_comm 0 w] at b
    linarith [(mem_ball.mp hz),(mem_ball.mp hw)]
  let Γ(t:unitInterval):=X j (Q.parameter j (line t))
  refine ⟨Γ,LipschitzWith.of_dist_le_mul (fun t u=>?_ ),?_,?_,?_⟩
  · have bound:=lip.dist_le_mul (line t) (ball_subset_closedBall (subdisk (dome t))) (line u) (ball_subset_closedBall (subdisk (dome u)))
    have ldist:dist (line t) (line u)=dist t u*dist z w:=dist_lineMap_lineMap _ _ _ _
    change dist (Γ t) (Γ u)≤(K:ℝ)*(dist (line t) (line u)) at bound
    rw [ldist] at bound
    exact bound.trans (by change (K:ℝ)*(dist t u*dist z w)≤((K:ℝ)*(D:ℝ))*dist t u; nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left sep (dist_nonneg (x:=t) (y:=u))) K.coe_nonneg])
  · simp [Γ,line,X]
  · simp [Γ,line,X]
  · intro t
    exact ⟨mem_range_self _,inside ⟨_,dome t,rfl⟩⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.actual_single_sheet_original_uniform_lipschitz_paths
