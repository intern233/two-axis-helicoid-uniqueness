import TwoAxisHelicoid.PaperRegularSupportPathBarrier

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Topology Metric Manifold InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- If only the origin can be singular, every tail of every continuous path
from the open halfspace to a nonzero point of the full supporting plane
must cross the accumulating leaf. -/
theorem BlowdownRegularAtlas.full_plane_leaf_forces_late_crossings_at_every_accessible_regular_point
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) {S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L) {x:E3} (reg:x∈L \ S)
    (regular:∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ y∈L,∀ V∈𝓝 y,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ y∉L,∃ V∈𝓝 y,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    (iso:S⊆{0}) (m:E3) (unit:‖m‖=1) (side:∀ y∈A.leaf x,0 < inner ℝ y m)
    (full:{y:E3|inner ℝ y m=0}⊆closure (A.leaf x)) (γ:C(unitInterval,E3))
    (above:∀ t:unitInterval,t<1 → 0 < inner ℝ (γ t) m) (finish:inner ℝ (γ 1) m=0) (nonzero:γ 1≠0) :
    ∀ b:unitInterval,b<1 → ∃ t:unitInterval,t∈Ioo b 1 ∧ γ t∈A.leaf x := by
  let H:C(unitInterval,ℝ):=⟨fun t=>inner ℝ (γ t) m,γ.continuous.inner continuous_const⟩
  let β:C(unitInterval,E3):=⟨fun t=>γ t-H t • m,γ.continuous.sub (H.continuous.smul continuous_const)⟩
  have plane(t:unitInterval):inner ℝ (β t) m=0:=by
    change inner ℝ (γ t-inner ℝ (γ t) m • m) m=0
    rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,unit];ring
  have β1:β 1=γ 1:=by change γ 1-inner ℝ (γ 1) m • m=γ 1;rw [finish,zero_smul,sub_zero]
  have nn:β ⁻¹' ({0}:Set E3)ᶜ∈𝓝 (1:unitInterval):=
    ((isClosed_singleton.isOpen_compl).preimage β.continuous).mem_nhds (by change β 1≠0;rwa [β1])
  obtain ⟨e,ep,inside⟩:=Metric.mem_nhds_iff.mp nn
  intro b blo
  let z:=max (b:ℝ) (1-e)
  have zlt:z<1:=max_lt (show (b:ℝ)<1 from blo) (by linarith)
  let u:unitInterval:=⟨(z+1)/2,by linarith [le_max_left (b:ℝ) (1-e),b.2.1],by linarith⟩
  have bu:b<u:=by change (b:ℝ)<(z+1)/2;linarith [show (b:ℝ)≤z from le_max_left _ _]
  have u1:u<1:=by change (z+1)/2<1;linarith
  have room(t:unitInterval)(ht:u≤t):dist t 1<e:=by
    change |(t:ℝ)-1|<e
    rw [abs_of_nonpos (sub_nonpos.mpr t.2.2)]
    change (z+1)/2≤(t:ℝ) at ht
    linarith [show 1-e≤z from le_max_right _ _]
  let tail:C(unitInterval,E3):=⟨fun t=>γ (max u t),γ.continuous.comp (continuous_const.max continuous_id)⟩
  have hs:0 < inner ℝ (tail 0) m:=by change 0 < inner ℝ (γ (max u 0)) m;rw [max_eq_left (show (0:unitInterval)≤u from bot_le)];exact above u u1
  have he:inner ℝ (tail 1) m=0:=by change inner ℝ (γ (max u 1)) m=0;rw [max_eq_right (show u≤(1:unitInterval) from le_top)];exact finish
  obtain ⟨t,between,meet⟩:=A.one_sided_leaf_blocks_every_approach_to_regular_support finer reg regular hits outside m unit side tail hs he
    (fun t bad=>(show β (max u t)≠0 from inside (room _ (le_max_left _ _))) (iso bad))
    (full (plane (max u 0)))
  exact ⟨max u t,⟨bu.trans_le (le_max_left _ _),max_lt u1 between.2⟩,meet⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.full_plane_leaf_forces_late_crossings_at_every_accessible_regular_point
