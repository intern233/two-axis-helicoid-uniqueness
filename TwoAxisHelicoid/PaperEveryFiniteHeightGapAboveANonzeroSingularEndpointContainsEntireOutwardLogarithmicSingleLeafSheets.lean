import TwoAxisHelicoid.PaperTheOpenSlabForcedByAnyNonzeroSingularEndpointContainsConnectedSingleLeafSectionsReachingEveryExteriorSphere
import TwoAxisHelicoid.PaperEveryFarPointOfABoundedHeightSingleLeafInAnUnmarkedBlowdownBeginsAnEntireOutwardLogarithmicHalfPlaneSheet

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- A full regular plane fixes the strict side of every other actual leaf. -/
theorem a_genuine_flat_plane_preserves_every_strict_height_order_on_an_actual_leaf
    (s:PaperSurface){a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(sh:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {n y:E3}{c:ℝ}(fc:IsFlatBlowdownPlane A n c)(yr:y∈L \ S)(ne:inner ℝ y n≠c):
    (∀z∈A.leaf y,c< inner ℝ z n) ∨ (∀z∈A.leaf y,inner ℝ z n<c) := by
  obtain ⟨q,qr,qc⟩:=fc.2.2.1
  have cnt:=flat_plane_singular_countable paper_unconditional_one_sided_disk_estimate s a sh finer A blow regular hits outside fc
  have full:A.leaf q={z:E3|inner ℝ z n=c}\S:=by
    rw [←qc] at cnt ⊢
    exact raw_single_flat_leaf_fills_plane_of_preconnected finer A regular hits outside qr fc.1
      (fc.2.2.2 q qr qc) (isPathConnected_plane_sdiff_of_countable_slice fc.1 cnt).isConnected.isPreconnected
  have diff:A.leaf y≠A.leaf q:=by intro eq;exact ne ((eq.trans full) ▸ A.mem_leaf_self y).1
  have sym(z:E3):inner ℝ n z=inner ℝ z n:=real_inner_comm z n
  have source:A.leaf q={z:E3|inner ℝ n z=inner ℝ n q}\S:=by
    rw [full];congr 1;ext w;change (inner ℝ w n=c) ↔ (inner ℝ n w=inner ℝ n q);rw [sym w,sym q,qc]
  simpa only [sym,qc] using A.whole_punctured_plane_strictly_separates_other_leaves yr source diff

/-- Between an actual singular endpoint and any higher genuine flat plane,
every nearby intermediate height reaches an entire exterior logarithmic sheet
of a single actual leaf through seeds at arbitrarily large projected radius. -/
theorem every_finitely_capped_upper_gap_above_a_nonzero_original_singularity_has_logarithmic_single_leaf_sheets_at_all_nearby_heights
    (s:PaperSurface){a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(sh:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    (N:s.carrier→E3)(nc:Continuous N)(unit:∀q,‖N q‖=1)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0):
    ∃(n:E3)(P:E3→L[ℝ]ℂ),IsFlatBlowdownPlane A n 0 ∧ ∀o∈S,o≠0 →
      IsFlatBlowdownPlane A n (inner ℝ o n) → ∀r>0,(∀w∈S,dist w o<r → inner ℝ w n≤ inner ℝ o n) →
      ∀b:ℝ,inner ℝ o n<b → IsFlatBlowdownPlane A n b → ∀ε>0,
      ∃δ>0,∀t∈Ioo (inner ℝ o n) (inner ℝ o n+δ),∃y∈L \ S,
        dist y o<ε ∧ inner ℝ y n=t ∧ (∀z∈A.leaf y,¬HasDoubleNormalSheets s N a l S L z) ∧
        (∀z∈A.leaf y,inner ℝ z n∈Ioo (inner ℝ o n) b) ∧
        ∀D:ℝ,∃w∈A.leaf y,inner ℝ w n=t ∧ D<‖P w‖ ∧
          ∃G:C({z:ℂ|0≤z.re},E3),G ⟨0,by simp⟩=w ∧
            ∀z:{z:ℂ|0≤z.re},G z∈A.leaf y ∧ P (G z)=Complex.exp z.val*P w := by
  obtain ⟨n,P,flat,_,split,sheets⟩:=every_bounded_height_single_leaf_of_an_arbitrary_original_blowdown_has_an_entire_outward_logarithmic_half_plane_through_every_far_seed
    s finer sh A blow regular hits outside N nc unit orth
  refine ⟨n,P,flat,?_⟩
  intro o so nz fo r rp terminal b ob fb ε ep
  obtain ⟨δ,dp,nearby⟩:=any_true_one_sided_singular_endpoint_of_an_arbitrary_original_surface_forces_unbounded_connected_single_leaf_sections_through_every_adjacent_height
    s finer sh A blow regular hits outside nc unit orth so nz fo rp terminal ep
  let H:=|inner ℝ o n|+|b|+1
  have hp:0<H:=by dsimp [H];positivity
  obtain ⟨R,_,lift⟩:=sheets H hp
  refine ⟨min δ (b-inner ℝ o n),lt_min dp (sub_pos.mpr ob),?_⟩
  intro t ht
  obtain ⟨y,yr,near,yt,single,U,_,_,sub,reach⟩:=nearby t ⟨ht.1,ht.2.trans_le (add_le_add_right (min_le_left _ _) _)⟩
  have tb:t<b:=by
    have h:=ht.2.trans_le (add_le_add_right (min_le_right δ (b-inner ℝ o n)) (inner ℝ o n))
    linarith
  have low:∀z∈A.leaf y,inner ℝ o n< inner ℝ z n:=by
    rcases a_genuine_flat_plane_preserves_every_strict_height_order_on_an_actual_leaf s finer sh A blow regular hits outside fo yr (yt ▸ ht.1.ne') with ok|bad
    · exact ok
    · exact absurd (bad y (A.mem_leaf_self _)) (by simpa only [yt] using ht.1.le.not_gt)
  have high:∀z∈A.leaf y,inner ℝ z n<b:=by
    rcases a_genuine_flat_plane_preserves_every_strict_height_order_on_an_actual_leaf s finer sh A blow regular hits outside fb yr (yt ▸ tb.ne) with bad|ok
    · exact absurd (bad y (A.mem_leaf_self _)) (by simpa only [yt] using tb.le.not_gt)
    · exact ok
  have bound(z:E3)(hz:z∈A.leaf y):|inner ℝ z n|≤H:=by
    have l:=neg_abs_le (inner ℝ o n)
    have hi:=le_abs_self b
    have lo:=low z hz
    have up:=high z hz
    dsimp [H];apply abs_le.mpr;constructor <;> linarith [abs_nonneg b,abs_nonneg (inner ℝ o n)]
  refine ⟨y,yr,near,yt,single,fun z hz=>⟨low z hz,high z hz⟩,?_⟩
  intro D
  let T:=max ‖y‖ (max D R+H+1)
  obtain ⟨w,wu,wn⟩:=reach T (le_max_left _ _)
  obtain ⟨wy,wt⟩:=sub wu
  have norm:=split w
  rw [wn] at norm
  have far:max D R<‖P w‖:=by
    have tail:max D R+H+1≤T:=le_max_right _ _
    linarith [bound w wy]
  have eq:A.leaf w=A.leaf y:=by
    rcases A.leaf_eq_or_disjoint w y with ok|dis
    · exact ok
    · exact False.elim (Set.disjoint_left.mp dis (A.mem_leaf_self _) wy)
  obtain ⟨G,g0,go⟩:=lift w (A.leaf_subset_regular yr wy) ((le_max_right _ _).trans_lt far) (eq ▸ bound) (eq ▸ single)
  refine ⟨w,wy,wt,(le_max_left _ _).trans_lt far,G,g0,?_⟩
  intro z
  exact ⟨eq ▸ (go z).1,(go z).2⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_genuine_flat_plane_preserves_every_strict_height_order_on_an_actual_leaf
#print axioms TwoAxisHelicoid.Paper.every_finitely_capped_upper_gap_above_a_nonzero_original_singularity_has_logarithmic_single_leaf_sheets_at_all_nearby_heights
