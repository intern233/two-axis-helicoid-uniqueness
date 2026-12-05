import TwoAxisHelicoid.PaperGenuineAxialCentralPlanesSeparateEveryMaterialConcentrationAndEveryDoubleLeafIntoTheirActualSingularLevels
import TwoAxisHelicoid.PaperArbitrarySingularSetPhysicalGapLeafBoundary
import TwoAxisHelicoid.PaperEveryMaterialLabelAboveAPlaneReachesTrueAxis
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace
/-- Every variable-height leaf reaches a full adjacent flat level of the
actual singular-height set. Physical area is needed only at a boundary
contact and gives one-sided inclusion into that set. -/
theorem raw_true_axial_flat_levels_bound_every_variable_leaf_by_a_whole_adjacent_physical_plane
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    {T:ChartedSpace ℂ s.image}(hT:IsComplexStructureOf s.image N T)
    (horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)(vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position)
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    (shrinks:Tendsto a atTop (𝓝 0)) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular:∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ x∈L,∀ V∈𝓝 x,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ x∉L,∃ V∈𝓝 x,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
     {n:E3}(axis:n=e1 ∨ n=e3)(flat:IsFlatBlowdownPlane A n 0):
    let J:Set ℝ:={t|t • n∈S}
      ∀ x ∈ L \ S, A.leaf x = {z : E3 | inner ℝ n z = inner ℝ n x} \ S ∨
        (∀ y ∈ A.leaf x, inner ℝ n y ∉ J) ∧ ∃ t ∈ J,
          {z : E3 | inner ℝ n z = t} ⊆ closure (A.leaf x) ∧
          ((∀ y ∈ A.leaf x, t < inner ℝ n y) ∨ (∀ y ∈ A.leaf x, inner ℝ n y < t)) ∧
          ∀ b ∈ Ioo (min (inner ℝ n x) t) (max (inner ℝ n x) t),
            b ∉ J ∧ ∃ y ∈ A.leaf x, inner ℝ n y = b := by
  intro J
  have unit:=flat.1
  obtain ⟨nc,un,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  obtain ⟨_,zj,_,eq,slices,dbl,planes⟩:=true_central_axis_separates_physical_mass_and_double_sheets_into_its_genuine_singular_height_levels s normal hT horizontal vertical finer shrinks A blowup regular hits outside axis flat
  intro x xr
  by_cases constant : ∀ y ∈ A.leaf x, inner ℝ n y = inner ℝ n x
  · left
    by_cases marked : inner ℝ n x ∈ J
    · exact planes x marked xr.2
    have emptySlice : S ∩ {z:E3 | inner ℝ n z = inner ℝ n x} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro z ⟨zs,ht⟩
      have nz : z ≠ 0 := by
        rintro rfl
        exact marked (ht ▸ (by rwa [inner_zero_right] : inner ℝ n (0:E3) ∈ J))
      have full := raw_nonzero_curvature_blowup_forces_physical_area_concentration s a A.positive shrinks nz (blowup z zs)
      have zc : z ∈ areaConcentrationSet (s.rescaledPhysicalArea a) (l:Filter ℕ) := fun V hV => (full V hV).mono_left finer
      exact marked (ht ▸ eq zc)
    have cnt : (S ∩ {z:E3 | inner ℝ z n = inner ℝ x n}).Countable := by
      have leftCnt : (S ∩ {z:E3 | inner ℝ n z = inner ℝ n x}).Countable := emptySlice ▸ countable_empty
      simpa only [real_inner_comm _ n] using leftCnt
    have tangent := A.leaf_tangent_of_constant_height xr (innerSL ℝ n) (d:=inner ℝ n x) (fun y hy=>constant y hy)
    have plane := raw_single_flat_leaf_fills_plane_of_preconnected finer A regular hits outside xr unit
      (fun y hy v hv => (real_inner_comm _ _).trans (tangent y hy v hv))
      (isPathConnected_plane_sdiff_of_countable_slice unit cnt).isConnected.isPreconnected
    simpa only [real_inner_comm _ n] using plane
  right
  push Not at constant
  obtain ⟨v,vx,vary⟩ := constant
  have xx := A.mem_leaf_self x
  let h := fun z:E3 => inner ℝ n z
  have ch : Continuous h := (innerSL ℝ n).continuous
  have different (y:E3) (hy:y∈A.leaf x) :
      A.leaf y ≠ {z:E3 | inner ℝ n z = inner ℝ n y} \ S := by
    intro flat
    rcases A.leaf_eq_or_disjoint x y with same|dis
    · have all := same.trans flat
      exact vary (((Set.ext_iff.mp all v).mp vx).1.trans (((Set.ext_iff.mp all x).mp xx).1.symm))
    · exact disjoint_left.mp dis hy (A.mem_leaf_self y)
  have avoids (y:E3) (hy:y∈A.leaf x) : h y∉J := fun hj =>
    different y hy (planes y hj (A.leaf_subset_regular xr hy).2)
  have single (y:E3) (hy:y∈A.leaf x) := fun d=>different y hy (dbl y (A.leaf_subset_regular xr hy) d)
  have conn := (A.leaf_isConnected x).isPreconnected
  have orient (t:ℝ) (tj:t∈J) : (∀ y∈A.leaf x, t<h y) ∨ (∀ y∈A.leaf x,h y<t) :=
    continuous_connected_set_avoiding_height_lies_on_one_side conn ch xx (fun y hy e => avoids y hy (e.symm ▸ tj))
  have n0 : (0:E3)∉A.leaf x := fun hx => avoids _ hx (by simpa only [h,inner_zero_right] using zj)
  have ext : ∃ y∈closure (A.leaf x), y≠0 ∧ y∉A.leaf x := by
    rcases orient 0 zj with pos|neg
    · apply A.single_halfspace_leaf_of_nonconstant_height_has_nonzero_boundary finer xr (fun q hq=>regular q hq.2) hits _ nc un orth single n unit n0
      · exact fun y hy => (real_inner_comm n y) ▸ (pos y hy).le
      · exact ⟨v,vx,by simpa only [real_inner_comm _ n] using vary⟩
    · apply A.single_halfspace_leaf_of_nonconstant_height_has_nonzero_boundary finer xr (fun q hq=>regular q hq.2) hits _ nc un orth single (-n) (by rwa [norm_neg]) n0
      · intro y hy
        rw [inner_neg_right,real_inner_comm n y]
        exact neg_nonneg.mpr (neg y hy).le
      · refine ⟨v,vx,?_⟩
        rw [inner_neg_right,inner_neg_right,ne_eq,neg_inj,real_inner_comm n v,real_inner_comm n x]
        exact vary
  obtain ⟨p,pc,pn,pe⟩ := ext
  have mass : p∈areaConcentrationSet (s.rescaledPhysicalArea a) (l:Filter ℕ) := by
    by_cases ps : p∈S
    · have full := raw_nonzero_curvature_blowup_forces_physical_area_concentration s a A.positive shrinks pn (blowup p ps)
      exact fun V hV => (full V hV).mono_left finer
    · by_contra missing
      exact pe (A.closure_of_regular_leaf_outside_concentration finer regular hits outside xr pc ps missing)
  have pj : h p∈J := eq mass
  have between (b:ℝ) (hb:b∈Ioo (min (h x) (h p)) (max (h x) (h p))) : b∉J ∧ ∃ y∈A.leaf x, h y=b := by
    obtain ⟨y,hy,e⟩ := continuous_connected_set_hits_all_heights_up_to_spatial_boundary conn ch xx pc hb
    exact ⟨e ▸ avoids y hy,y,hy,e⟩
  refine ⟨avoids,h p,pj,?_,orient _ pj,between⟩
  rcases orient _ pj with pos|neg
  · apply raw_one_sided_area_gap_forces_entire_supporting_plane s a shrinks finer A blowup regular hits outside xr unit pos (slices _) ⟨p,pc,pn,rfl⟩
    intro y lo hi yc
    have dir := (pos _ xx).le
    exact (between (h y) (by rw [min_eq_right dir,max_eq_left dir]; exact ⟨lo,hi⟩)).1 (eq yc)
  · have negS : (S ∩ {z:E3 | inner ℝ (-n) z = -(h p)}).Countable := by simpa only [inner_neg_left,neg_inj] using slices _
    have side (y:E3) (hy:y∈A.leaf x) : -(h p) < inner ℝ (-n) y := by rw [inner_neg_left]; exact neg_lt_neg (neg y hy)
    have all := raw_one_sided_area_gap_forces_entire_supporting_plane s a shrinks finer A blowup regular hits outside xr (n := -n) (by rwa [norm_neg]) side negS
      ⟨p,pc,pn,by rw [inner_neg_left]⟩ (by
        intro y lo hi yc
        rw [inner_neg_left] at lo
        rw [inner_neg_left,inner_neg_left] at hi
        have dir := (neg _ xx).le
        apply (between (h y) ?_).1 (eq yc)
        exact ⟨(min_le_left _ _).trans_lt (neg_lt_neg_iff.mp hi),(neg_lt_neg_iff.mp lo).trans_le (le_max_right _ _)⟩)
    simpa only [inner_neg_left,neg_inj] using all


/-- The same actual axis is a supporting plane normal for every leaf. -/
theorem every_leaf_of_a_genuine_two_axis_central_plane_blowdown_contains_a_whole_parallel_plane_in_its_closure
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    {T:ChartedSpace ℂ s.image}(hT:IsComplexStructureOf s.image N T)
    (horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)(vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position)
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    (shrinks:Tendsto a atTop (𝓝 0)) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular:∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ x∈L,∀ V∈𝓝 x,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ x∉L,∃ V∈𝓝 x,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
     {m:E3}(axis:m=e1 ∨ m=e3)(flat:IsFlatBlowdownPlane A m 0):
    ∀x∈L\S,∃c:ℝ,{z:E3|inner ℝ m z=c}⊆closure (A.leaf x):=by
  have dim:dimH S≤1:=(raw_blowdown_singular_projection_cover s a shrinks finer A blowup regular hits outside).1
  intro x xr
  rcases raw_true_axial_flat_levels_bound_every_variable_leaf_by_a_whole_adjacent_physical_plane s normal hT horizontal vertical finer shrinks A blowup regular hits outside axis flat x xr with eq|⟨_,c,_,inc,_⟩
  · refine ⟨inner ℝ m x,?_⟩
    rw [eq]
    exact physical_affine_plane_is_in_closure_of_plane_off_one_dimensional_set dim flat.1 _
  · exact ⟨c,inc⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_true_axial_flat_levels_bound_every_variable_leaf_by_a_whole_adjacent_physical_plane
#print axioms TwoAxisHelicoid.Paper.every_leaf_of_a_genuine_two_axis_central_plane_blowdown_contains_a_whole_parallel_plane_in_its_closure
