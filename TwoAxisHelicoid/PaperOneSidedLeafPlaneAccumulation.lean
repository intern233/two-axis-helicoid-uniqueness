import TwoAxisHelicoid.PaperRegularLeafClosureDisk
import TwoAxisHelicoid.PaperSupportingPlaneRegularHarmonicDisk
import TwoAxisHelicoid.PaperSinglePlanarLeafFillsPlane

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Filter Metric Topology InnerProductSpace

open scoped Topology RealInnerProductSpace
/-- A regular contact of the closure of a one-sided leaf propagates
over the entire supporting plane with a countable singular slice. -/
theorem BlowdownRegularAtlas.one_sided_leaf_closure_contains_supporting_plane
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) {S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L)
    (regular:∀ y∉S,∃ V∈𝓝 y,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,
      a j • coordinateToEuclidean (s.position p)∈V → surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ v∈L,∀ V∈𝓝 v,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ v∉L,∃ V∈𝓝 v,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    {x n:E3} (rx:x∈L\S) (unit:‖n‖=1) {t:ℝ}
    (oneSide:∀ v∈A.leaf x,t≤⟪v,n⟫_ℝ)
    (slice:({v:E3|⟪v,n⟫_ℝ=t}∩S).Countable)
    (touch:∃ y∈closure (A.leaf x),y∉S ∧ ⟪y,n⟫_ℝ=t):
    {v:E3|⟪v,n⟫_ℝ=t}\S ⊆ closure (A.leaf x) := by
  let C:=closure (A.leaf x)
  let P: Set E3:={v:E3|⟪v,n⟫_ℝ=t}\S
  have clSide:C⊆{v:E3|t≤⟪v,n⟫_ℝ}:=closure_minimal (fun z hz=>oneSide z hz)
    (isClosed_le continuous_const (continuous_id.inner continuous_const))
  have pointwise(z:↥(P∩C)):∃ W:Set E3,IsOpen W ∧ (z:E3)∈W ∧ W∩P⊆C:=by
    obtain ⟨d,dp,Y,center,img,harm,an,inj⟩:=A.regular_leaf_closure_contains_harmonic_disk finer rx z.2.2 z.2.1.2
      (regular z z.2.1.2) hits outside
    have z0:(0:ℂ)∈ball 0 d:=mem_ball_self dp
    obtain ⟨W,op,at_zero,within⟩:=supporting_plane_neighborhood_in_harmonic_disk Y n unit dp
      (harm 0 z0) ((an 0 z0).contDiffAt) (inj 0 z0) (fun w hw=>by rw [center,z.2.1.1];exact clSide (img hw))
    refine ⟨W,op,center ▸ at_zero,?_⟩
    rintro v ⟨vw,vp⟩
    exact img.image_subset (within ⟨vw,by rw [center,z.2.1.1];exact vp.1⟩)
  choose W op near within using pointwise
  let O:=⋃ z:↥(P∩C),W z
  have wo:IsOpen O:=isOpen_iUnion op
  have caught:O∩P⊆C:=by
    rintro v ⟨hv,vp⟩
    obtain ⟨z,mem⟩:=mem_iUnion.mp hv
    exact within z ⟨mem,vp⟩
  have covered:P⊆O∪Cᶜ:=by
    intro z zp
    by_cases zc:z∈C
    · exact Or.inl (mem_iUnion.mpr ⟨⟨z,zp,zc⟩,near _⟩)
    · exact Or.inr zc
  obtain ⟨y,cy,ys,yt⟩:=touch
  have yp:y∈P:=⟨yt,ys⟩
  have sCount:(S∩{v:E3|⟪v,n⟫_ℝ=⟪y,n⟫_ℝ}).Countable:=by rwa [yt,Set.inter_comm]
  have cP:IsPreconnected P:=by
    simpa only [P,yt] using (isPathConnected_plane_sdiff_of_countable_slice unit sCount).isConnected.isPreconnected
  intro v vp
  by_contra vc
  obtain ⟨w,wp,wo,wc⟩:=cP O Cᶜ wo isClosed_closure.isOpen_compl covered
    ⟨y,yp,mem_iUnion.mpr ⟨⟨y,yp,cy⟩,near _⟩⟩ ⟨v,vp,vc⟩
  exact wc (caught ⟨wo,wp⟩)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.one_sided_leaf_closure_contains_supporting_plane
