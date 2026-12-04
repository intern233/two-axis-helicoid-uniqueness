import TwoAxisHelicoid.PaperLowLeafNormalPathLifts

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Topology Metric Manifold InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- A spatial path reaching the regular support plane from above must
cross the accumulating leaf if the whole projected path is regular and
its first projection lies in the leaf closure. No smoothness is needed. -/
theorem BlowdownRegularAtlas.one_sided_leaf_blocks_every_approach_to_regular_support
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) {S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L) {x:E3} (reg:x∈L \ S)
    (regular:∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ y∈L,∀ V∈𝓝 y,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ y∉L,∃ V∈𝓝 y,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    (m:E3) (unit:‖m‖=1) (side:∀ y∈A.leaf x,0 < inner ℝ y m) (γ:C(unitInterval,E3))
    (start:0 < inner ℝ (γ 0) m) (finish:inner ℝ (γ 1) m=0)
    (avoids:∀ t,γ t-inner ℝ (γ t) m • m∉S)
    (contact:γ 0-inner ℝ (γ 0) m • m∈closure (A.leaf x)) :
    ∃ t:unitInterval,t∈Ioo 0 1 ∧ γ t∈A.leaf x := by
  let H:C(unitInterval,ℝ):=⟨fun t=>inner ℝ (γ t) m,γ.continuous.inner continuous_const⟩
  let β:C(unitInterval,E3):=⟨fun t=>γ t-H t • m,γ.continuous.sub (H.continuous.smul continuous_const)⟩
  have plane(t:unitInterval):inner ℝ (β t) m=0:=by
    change inner ℝ (γ t-inner ℝ (γ t) m • m) m=0
    rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,unit]
    ring
  obtain ⟨h,good⟩:=A.one_sided_leaf_lifts_normal_to_every_support_plane_path finer reg regular hits outside m unit
    side β plane avoids contact (H 0) start
  have first:h 0<H 0:=(good 0).2.1
  have last:H 1<h 1:=by change inner ℝ (γ 1) m<h 1;rw [finish];exact (good 1).1
  obtain ⟨t,eq⟩:=intermediate_value_univ₂ h.continuous H.continuous first.le last.le
  have t0:t≠0:=fun e=>first.ne (e ▸ eq)
  have t1:t≠1:=fun e=>last.ne (e ▸ eq.symm)
  refine ⟨t,⟨bot_lt_iff_ne_bot.mpr t0,lt_top_iff_ne_top.mpr t1⟩,?_⟩
  have geom:γ t-H t • m+h t • m∈A.leaf x:=(good t).2.2
  rwa [eq,sub_add_cancel] at geom
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.one_sided_leaf_blocks_every_approach_to_regular_support
