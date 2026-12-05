import TwoAxisHelicoid.PaperEveryRegularHeightPointStrictlyBetweenTwoFlatPlanesAndNearASingularityFreeBoundaryLevelOfAnUnmarkedBlowdownIsItselfAtAGenuineFlatHeight
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace
/-- The flat material bands next to an empty singular-height window use the
prescribed orientation of any genuine flat plane of the same raw blowdown. -/
theorem any_chosen_genuine_normal_has_flat_material_heights_inside_either_singularity_free_face
    (s:PaperSurface){a:ℕ→ℝ}{l:Ultrafilter ℕ}(fine:(l:Filter ℕ)≤atTop)(sh:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧ B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (reg:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V→surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (off:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {m:E3}{h:ℝ}(known:IsFlatBlowdownPlane A m h):
    ∀u v t δ:ℝ,IsFlatBlowdownPlane A m u→IsFlatBlowdownPlane A m v→
      (t=u ∨ t=v)→(∀w∈S,δ≤|inner ℝ w m-t|)→∀x∈L,inner ℝ x m∈Ioo u v→
      |inner ℝ x m-t|<δ→IsFlatBlowdownPlane A m (inner ℝ x m):=by
  let F:=fun p:E3=>∀u v t δ:ℝ,IsFlatBlowdownPlane A p u→IsFlatBlowdownPlane A p v→
    (t=u ∨ t=v)→(∀w∈S,δ≤|inner ℝ w p-t|)→∀x∈L,inner ℝ x p∈Ioo u v→
    |inner ℝ x p-t|<δ→IsFlatBlowdownPlane A p (inner ℝ x p)
  have neg(p:E3)(orig:F p):F (-p):=by
    intro u v t δ low high side free x xl between near
    have low':IsFlatBlowdownPlane A p (-v):=by simpa only [neg_neg] using flat_plane_neg_normal A high
    have high':IsFlatBlowdownPlane A p (-u):=by simpa only [neg_neg] using flat_plane_neg_normal A low
    have diff(w:E3):|inner ℝ w p- -t|=|inner ℝ w (-p)-t|:=by rw [inner_neg_right,show -inner ℝ w p-t= -(inner ℝ w p- -t) by ring,abs_neg]
    have side': -t= -v ∨ -t= -u:=side.elim (fun e=>Or.inr (congrArg Neg.neg e)) (fun e=>Or.inl (congrArg Neg.neg e))
    rw [inner_neg_right] at between
    have b:inner ℝ x p∈Ioo (-v) (-u):=by rcases between with ⟨lo,hi⟩;constructor <;> linarith
    have out:=orig (-v) (-u) (-t) δ low' high' side' (fun w hw=>diff w ▸ free w hw) x xl b ((diff x).trans_lt near)
    simpa only [inner_neg_right] using flat_plane_neg_normal A out
  obtain ⟨n,central,f⟩:=an_unmarked_raw_atlas_has_only_genuine_flat_material_heights_just_inside_either_uniformly_singularity_free_face s fine sh A blow reg hits off
  rcases flat_blowdown_planes_parallel paper_unconditional_one_sided_disk_estimate s a sh fine A blow reg hits off known central with same|opp
  · rw [same];exact f
  · rw [opp];exact neg n f
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.any_chosen_genuine_normal_has_flat_material_heights_inside_either_singularity_free_face
