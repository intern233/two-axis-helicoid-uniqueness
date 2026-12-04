import TwoAxisHelicoid.PaperCompactLowLeafSections
import TwoAxisHelicoid.PaperArbitrarilyLowPathLift
import Mathlib.Topology.MetricSpace.Thickening

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Topology Metric Manifold InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- Every compact path in the regular part of the support plane lifts exactly
to the actual one-sided leaf at arbitrarily small positive height, provided
the starting point of the path lies in its closure. The chosen lift need
not be closed when the base path is a loop. -/
theorem BlowdownRegularAtlas.arbitrarily_low_exact_lifts_of_support_plane_paths
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) {S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L) {x:E3} (reg:x∈L \ S)
    (regular:∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ y∈L,∀ V∈𝓝 y,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ y∉L,∃ V∈𝓝 y,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    (P:E3→L[ℝ]ℂ) (T:E3→L[ℝ]ℝ) (base:C(ℂ,E3))
    (split:∀ q:E3,‖q‖≤‖P q‖+|T q|) (heightDist:∀ q,dist q (base (P q))≤|T q|)
    (baseP:∀ z,P (base z)=z) (baseT:∀ z,T (base z)=0)
    (side:∀ y∈A.leaf x,0<T y) (β:C(unitInterval,ℂ)) (avoids:∀ t,base (β t)∉S)
    (contact:base (β 0)∈closure (A.leaf x)) :
    ∀ ε:ℝ,0<ε → ∃ γ:C(unitInterval,E3),∀ t,
      γ t∈A.leaf x ∧ P (γ t)=β t ∧ T (γ t)<ε := by
  let K:=range (base ∘ β)
  have kc:IsCompact K:=isCompact_range (base.continuous.comp β.continuous)
  have ks:Disjoint K S:=Set.disjoint_left.mpr (by rintro _ ⟨t,rfl⟩;exact avoids t)
  have atK(t:unitInterval):base (β t)∈K:=mem_range_self t
  obtain ⟨U,op,inc,ρ,δ,rp,dp,slices⟩:=A.compact_low_one_sided_leaf_uniform_planar_sections
    finer kc ⟨base (β 0),atK 0⟩ ks regular hits outside
  obtain ⟨e,ep,tube⟩:=kc.exists_thickening_subset_open op inc
  let b:=min δ e
  have bp:0<b:=lt_min dp ep
  have leafEq(y:E3)(hy:y∈A.leaf x):A.leaf y=A.leaf x:=(A.leaf_eq_or_disjoint _ _).resolve_right
    (Set.not_disjoint_iff.mpr ⟨y,A.mem_leaf_self _,hy⟩)
  have graph(y:E3)(hy:y∈A.leaf x)(yu:y∈U)(low:T y<δ):∃ f:ball (P y) ρ→E3,Continuous f ∧
      (∀ z:ball (P y) ρ,(z:ℂ)=P y → f z=y) ∧ ∀ z:ball (P y) ρ,f z∈A.leaf x ∧ P (f z)=z ∧ T (f z)≤8*T y := by
    obtain ⟨f,cf,center,prop⟩:=slices y ⟨A.leaf_subset_regular reg hy,yu⟩ P T split ((leafEq y hy) ▸ side) low
    refine ⟨f,cf,center,fun z=>?_⟩
    simpa only [leafEq y hy] using prop z
  apply lift_compact_path_in_arbitrarily_low_sections (A.leaf x) P T β rp bp side
  · intro ε eps
    let bound:=min δ (ε/8)
    have boundPos:0<bound:=lt_min dp (div_pos eps (by norm_num))
    let V:=U∩(P ⁻¹' ball (β 0) ρ)∩(T ⁻¹' Iio bound)
    have vo:IsOpen V:=(op.inter (isOpen_ball.preimage P.continuous)).inter (isOpen_Iio.preimage T.continuous)
    have vin:base (β 0)∈V:=⟨⟨inc (atK 0),by change P (base (β 0))∈ball (β 0) ρ;rw [baseP];exact mem_ball_self rp⟩,by
      change T (base (β 0))<bound
      rwa [baseT]⟩
    obtain ⟨y,⟨⟨yu,ynear⟩,ylow⟩,hy⟩:=_root_.mem_closure_iff.mp contact V vo vin
    change T y<bound at ylow
    obtain ⟨f,_,_,prop⟩:=graph y hy yu (ylow.trans_le (min_le_left _ _))
    have inBall:β 0∈ball (P y) ρ:=by
      change dist (β 0) (P y)<ρ
      rw [dist_comm]
      exact ynear
    obtain ⟨fy,fp,fh⟩:=prop ⟨β 0,inBall⟩
    exact ⟨_,fy,fp,fh.trans_lt (by linarith [ylow.trans_le (min_le_right δ (ε/8))])⟩
  · intro t y hy proj low
    have hdist:dist y (base (β t))<e:=by
      rw [←proj]
      have h:=heightDist y
      rw [abs_of_pos (side y hy)] at h
      exact h.trans_lt (low.trans_le (min_le_right _ _))
    exact graph y hy (tube (Metric.mem_thickening_iff.mpr ⟨_,atK t,hdist⟩)) (low.trans_le (min_le_left _ _))

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.arbitrarily_low_exact_lifts_of_support_plane_paths
