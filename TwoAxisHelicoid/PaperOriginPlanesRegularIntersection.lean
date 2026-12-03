import TwoAxisHelicoid.PaperSinglePlanarLeafFillsPlane
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Analysis.Real.Cardinality

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- Two planes through the origin have a whole line in common. If the first plane's singular slice is countable, the common line contains a regular point. -/
theorem origin_planes_intersect_outside_countable_slice (n m:E3) (unit:‖n‖=1)
    {S:Set E3} (count:(S ∩ {y:E3|inner ℝ y n=0}).Countable):
    ∃ y:E3,y∉S ∧ inner ℝ y n=0 ∧ inner ℝ y m=0 := by
  let K:=normalReferencePlane n
  let h:K→ₗ[ℝ]ℝ:=(innerSL ℝ m).toLinearMap.comp K.subtype
  have noninj:¬Injective h:=by
    intro inj
    have dim:=LinearMap.finrank_le_finrank_of_injective inj
    change Module.finrank ℝ (normalReferencePlane n)≤Module.finrank ℝ ℝ at dim
    rw [normalReferencePlane_finrank unit,Module.finrank_self] at dim
    omega
  have nk:LinearMap.ker h≠⊥:=fun eq=>noninj ((LinearMap.ker_eq_bot).mp eq)
  obtain ⟨v,hv,vn⟩:=(LinearMap.ker h).ne_bot_iff.mp nk
  let w:E3:=v
  have wn:w≠0:=fun h=>vn (Subtype.ext h)
  have hn:inner ℝ w n=0:=(normalReferencePlane_mem n _).mp v.property
  have hm:inner ℝ w m=0:=(real_inner_comm _ _).trans (show inner ℝ m w=0 from hv)
  let f:=fun t:ℝ=>t • w
  have fi:Injective f:=smul_left_injective ℝ wn
  have ort (t:ℝ):inner ℝ (f t) n=0 ∧ inner ℝ (f t) m=0:=by
    simp [f,real_inner_smul_left,hn,hm]
  have c0:(f ⁻¹' (S ∩ {y:E3|inner ℝ y n=0})).Countable:=count.preimage fi
  have c:(f ⁻¹' S).Countable:=c0.mono (by intro t ht; exact ⟨ht,(ort t).1⟩)
  have proper:f ⁻¹' S≠univ:=by
    intro e
    rw [e] at c
    exact Set.not_countable_univ c
  obtain ⟨t,out⟩:=(Set.ne_univ_iff_exists_notMem _).mp proper
  exact ⟨f t,out,(ort t).1,(ort t).2⟩

/-- Regular leaves that individually fill planes through the origin coincide if their respective planar intersections with the singular set are countable. No common normal is given in advance. -/
theorem BlowdownRegularAtlas.origin_plane_leaves_coincide
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (bounded:∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,
      a j • coordinateToEuclidean (s.position p)∈V → surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ z∈L,∀ V∈𝓝 z,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ z∉L,∃ V∈𝓝 z,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    {x y n m:E3} (hx:x∈L \ S) (hy:y∈L \ S) (un:‖n‖=1) (um:‖m‖=1)
    (xn:inner ℝ x n=0) (ym:inner ℝ y m=0)
    (nx:∀ z∈A.leaf x,∀ v∈A.tangentPlane z,inner ℝ (coordinateToEuclidean v) n=0)
    (my:∀ z∈A.leaf y,∀ v∈A.tangentPlane z,inner ℝ (coordinateToEuclidean v) m=0)
    (cn:(S ∩ {z:E3|inner ℝ z n=0}).Countable) (cm:(S ∩ {z:E3|inner ℝ z m=0}).Countable) :
    A.leaf x=A.leaf y := by
  have px:=raw_one_flat_leaf_fills_its_plane finer A bounded hits outside hx un nx (by simpa only [xn] using cn)
  have py:=raw_one_flat_leaf_fills_its_plane finer A bounded hits outside hy um my (by simpa only [ym] using cm)
  obtain ⟨z,out,hn,hm⟩:=origin_planes_intersect_outside_countable_slice n m un cn
  have zx:z∈A.leaf x:=px ▸ ⟨hn.trans xn.symm,out⟩
  have zy:z∈A.leaf y:=py ▸ ⟨hm.trans ym.symm,out⟩
  exact (A.leaf_eq_or_disjoint x y).resolve_right (fun h=>Set.disjoint_left.mp h zx zy)

end TwoAxisHelicoid.Paper
