import TwoAxisHelicoid.PaperHarmonicLowPlaqueChords
import TwoAxisHelicoid.PaperPlanarInverseFromLowerChords
import TwoAxisHelicoid.PaperRawRegularUniformLeafDisks

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Topology Metric Manifold InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- Near a regular point, every sufficiently low sheet of a one-sided
leaf contains a continuous graph over a planar disk of fixed radius,
starting at its given center and staying within eight times its height.
All three scales are independent of the leaf and the starting height. -/
theorem BlowdownRegularAtlas.low_one_sided_leaf_uniform_planar_sections
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) {S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L) {x:E3} (ns:x∉S)
    (regular:∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ y∈L,∀ V∈𝓝 y,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ y∉L,∃ V∈𝓝 y,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V) :
    ∃ η ρ δ:ℝ,0<η ∧ 0<ρ ∧ 0<δ ∧ ∀ y∈L \ S,dist y x<η →
      ∀ (P:E3→L[ℝ]ℂ) (T:E3→L[ℝ]ℝ), (∀ q:E3,‖q‖≤‖P q‖+|T q|) →
      (∀ q∈A.leaf y,0<T q) → T y<δ →
      ∃ f:ball (P y) ρ→E3,Continuous f ∧
        (∀ b:ball (P y) ρ,(b:ℂ)=P y → f b=y) ∧
        ∀ b:ball (P y) ρ,f b∈A.leaf y ∧ P (f b)=b ∧ T (f b)≤8*T y := by
  obtain ⟨η,d,c,_,ep,dp,domain,cp,_,disks⟩:=raw_regular_leaves_have_uniform_embedded_closed_disks finer A ns regular hits outside
  let r:=d/4
  let k:=c/2
  let δ:=c*d/128
  have rp:0<r:=by dsimp [r];positivity
  have kp:0<k:=half_pos cp
  have δp:0<δ:=by dsimp [δ];positivity
  refine ⟨η,k*r,δ,ep,mul_pos kp rp,δp,?_⟩
  intro y reg near P T split pos low
  obtain ⟨Q,_,contained,chord,_⟩:=disks y reg.1 near
  let Y:=coordinateToEuclidean ∘ Q.position
  let F:=P ∘ Y
  let H:=T ∘ Y
  have center:Y 0=y:=Q.center
  have f0:F 0=P y:=congrArg P center
  have h0:H 0=T y:=congrArg T center
  have sub:closedBall (0:ℂ) r⊆closedBall 0 d:=closedBall_subset_closedBall (by dsimp [r];linarith)
  have inside:closedBall (0:ℂ) r⊆ball 0 (1/4096):=sub.trans (closedBall_subset_ball domain)
  have cf(z:ℂ)(hz:z∈closedBall 0 r):ContDiffAt ℝ 1 F z:=
    P.contDiff.contDiffAt.comp z (coordinateToEuclidean.contDiff.contDiffAt.comp z (Q.analytic z (inside hz)).contDiffAt)
  have harmonic:HarmonicOnNhd H (ball 0 d):=fun z hz=>
    ((Q.harmonic z (ball_subset_ball domain.le hz)).comp_CLM coordinateToEuclidean).comp_CLM T
  obtain ⟨height,hslope⟩:=positive_harmonic_disk_quarter_height_chords dp harmonic
    (fun z hz=>pos _ (contained z (ball_subset_closedBall hz)))
  have tiny:64*H 0/d≤k:=by
    rw [h0]
    apply (div_le_iff₀ dp).mpr
    dsimp [k,δ] at *
    linarith
  have lower(u:ℂ)(hu:u∈closedBall 0 r)(v:ℂ)(hv:v∈closedBall 0 r):k*dist u v≤dist (F u) (F v):=by
    have ch:c*dist u v≤dist (Y u) (Y v):=(chord u (sub hu) v (sub hv)).1
    have parts:dist (Y u) (Y v)≤dist (F u) (F v)+|H u-H v|:=by
      simpa only [dist_eq_norm,map_sub,F,H,comp_apply] using split (Y u-Y v)
    have dh:|H u-H v|≤k*dist u v:=(hslope v hv u hu).trans (mul_le_mul_of_nonneg_right tiny dist_nonneg)
    dsimp [k] at dh ⊢
    nlinarith only [ch,parts,dh]
  obtain ⟨J,cj,jprop,jlower⟩:=planar_chart_inverse_from_lower_chords rp kp
    (fun z hz=>(cf z hz).continuousAt.continuousWithinAt) (fun z hz=>cf z (ball_subset_closedBall hz)) lower
  have res:∃ f:ball (F 0) (k*r)→E3,Continuous f ∧
        (∀ b:ball (F 0) (k*r),(b:ℂ)=F 0 → f b=y) ∧
        ∀ b:ball (F 0) (k*r),f b∈A.leaf y ∧ P (f b)=b ∧ T (f b)≤8*T y := by
    have cy:ContinuousOn Y (ball 0 r):=coordinateToEuclidean.continuous.comp_continuousOn
      (Q.analytic.continuousOn.mono (ball_subset_closedBall.trans inside))
    refine ⟨Y ∘ J,cy.comp_continuous cj (fun b=>(jprop b).1),?_,?_⟩
    · intro b at0
      have eq:F (J b)=F 0 := (jprop b).2.trans at0
      have dl:=lower (J b) (ball_subset_closedBall (jprop b).1) 0 (mem_closedBall_self rp.le)
      rw [eq,dist_self] at dl
      have same:J b=0:=dist_le_zero.mp (nonpos_of_mul_nonpos_right dl kp)
      change Y (J b)=y
      rwa [same]
    · intro b
      have hb:=ball_subset_closedBall (jprop b).1
      refine ⟨contained _ (sub hb),(jprop b).2,?_⟩
      change H (J b)≤8*T y
      rw [←h0]
      exact height (J b) hb
  rwa [f0] at res
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.low_one_sided_leaf_uniform_planar_sections
