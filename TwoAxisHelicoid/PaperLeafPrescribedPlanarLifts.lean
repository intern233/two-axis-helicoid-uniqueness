import TwoAxisHelicoid.PaperCompactLowLeafSections
import TwoAxisHelicoid.PaperLowPrescribedPathLift
import Mathlib.Topology.MetricSpace.Thickening

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Topology Metric Manifold InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- Every sufficiently low point over the beginning of the prescribed path
admits an exact lift on the same leaf, with a uniform height factor. -/
theorem BlowdownRegularAtlas.exact_lifts_from_every_low_point_of_support_plane_paths
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) {S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L) {x:E3} (reg:x∈L \ S)
    (regular:∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ y∈L,∀ V∈𝓝 y,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ y∉L,∃ V∈𝓝 y,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    (P:E3→L[ℝ]ℂ) (T:E3→L[ℝ]ℝ) (base:C(ℂ,E3))
    (split:∀ q:E3,‖q‖≤‖P q‖+|T q|) (heightDist:∀ q,dist q (base (P q))≤|T q|)
       (side:∀ y∈A.leaf x,0<T y) (β:C(unitInterval,ℂ)) (avoids:∀ t,base (β t)∉S) :
    ∃ C δ:ℝ,1≤C ∧ 0<δ ∧ ∀ y∈A.leaf x,P y=β 0 → C*T y<δ →
      ∃ γ:C(unitInterval,E3),γ 0=y ∧ ∀ t,γ t∈A.leaf x ∧ P (γ t)=β t ∧ T (γ t)≤C*T y := by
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
  obtain ⟨C,one,lift⟩:=lift_compact_path_from_every_low_start (A.leaf x) P T β rp side (δ:=b) (by
    intro t y hy proj low
    have hdist:dist y (base (β t))<e:=by
      rw [←proj]
      have h:=heightDist y
      rw [abs_of_pos (side y hy)] at h
      exact h.trans_lt (low.trans_le (min_le_right _ _))
    exact graph y hy (tube (Metric.mem_thickening_iff.mpr ⟨_,atK t,hdist⟩)) (low.trans_le (min_le_left _ _)))
  exact ⟨C,b,one,bp,lift⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.exact_lifts_from_every_low_point_of_support_plane_paths
