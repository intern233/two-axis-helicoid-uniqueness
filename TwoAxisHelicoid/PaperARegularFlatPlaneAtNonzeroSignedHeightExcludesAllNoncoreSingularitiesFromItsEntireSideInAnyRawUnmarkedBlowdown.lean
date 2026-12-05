import TwoAxisHelicoid.PaperEveryGenuineFlatLevelOnTheSameSignedSideAsAnyNonzeroSpatialSingularityOfAnUnmarkedBlowdownContainsATrueCurvatureSingularity
import TwoAxisHelicoid.PaperNearASingularityFreeSignedUnitFaceAllMaterialAtEverySupportedHeightTowardTheCentralPlaneHasThatPlaneAndUniformOriginalNormalOnCompactSets
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace
/-- A singularity-free genuine unit-offset plane confines every noncore
singularity strictly to the opposite open halfspace. The whole closed strip
from the core to the offset then has only genuine flat material heights. -/
theorem a_genuine_regular_unit_offset_plane_excludes_every_noncore_singularity_from_its_whole_side_and_flattens_the_entire_inner_strip
    (s:PaperSurface){a:ℕ→ℝ}{l:Ultrafilter ℕ}(fine:(l:Filter ℕ)≤atTop)(sh:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧ B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (reg:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V→surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (off:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    (zero:(0:E3)∈S){m:E3}{σ:ℝ}(sg:σ=1 ∨ σ= -1)(central:IsFlatBlowdownPlane A m 0)(face:IsFlatBlowdownPlane A m σ)
    (none:∀v∈S,inner ℝ v m≠σ):
    (∀v∈S,v≠0→σ*inner ℝ v m<0) ∧
    (∀z∈L,σ*inner ℝ z m∈Icc (0:ℝ) 1→IsFlatBlowdownPlane A m (inner ℝ z m)) ∧
    ∀{N:E3→E3},IsGeometricUnitNormalField s.image N→∀K:Set E3,IsCompact K→(0:E3)∉K→
      (∀z∈K,σ*inner ℝ z m∈Icc (0:ℝ) 1)→∀η>0,
      ∀ᶠ i in (l:Filter ℕ),∀q:s.carrier,a i • coordinateToEuclidean (s.position q)∈K→
      ‖N (coordinateToEuclidean (s.position q))-m‖<η ∨ ‖N (coordinateToEuclidean (s.position q))+m‖<η:=by
  have neg(v:E3)(vs:v∈S)(nz:v≠0):σ*inner ℝ v m<0:=by
    by_contra! h
    have side:(0 ≤ inner ℝ v m ∧ 0≤σ) ∨ (inner ℝ v m≤0 ∧ σ≤0):=by
      rcases sg with e|e
      · rw [e,one_mul] at h;exact Or.inl ⟨h,e ▸ zero_le_one⟩
      · rw [e,neg_one_mul] at h;exact Or.inr ⟨by linarith,e ▸ (by norm_num)⟩
    obtain ⟨w,ws,atw⟩:=every_genuine_flat_level_on_the_same_signed_side_as_a_nonzero_spatial_singularity_has_its_own_singularity s fine sh A blow reg hits off zero central vs nz face side
    exact none w ws atw
  have free(v:E3)(vs:v∈S):1≤|inner ℝ v m-σ|:=by
    by_cases zv:v=0
    · subst v;rcases sg with e|e <;> rw [e,inner_zero_left] <;> norm_num
    have below:=neg v vs zv
    rcases sg with e|e
    · rw [e,one_mul] at below
      rw [e,abs_of_neg (by linarith)];linarith
    · rw [e,neg_one_mul] at below
      rw [e,abs_of_pos (by linarith)];linarith
  obtain ⟨flat,_⟩:=an_inner_strip_near_a_signed_unit_flat_face_has_only_flat_regular_material_and_uniform_original_normal_lines s fine sh A blow reg hits off sg central face free
  have plane(z:E3)(zl:z∈L)(bound:σ*inner ℝ z m∈Icc (0:ℝ) 1):IsFlatBlowdownPlane A m (inner ℝ z m):=by
    by_cases h:inner ℝ z m=0
    · rw [h];exact central
    apply (flat z ⟨bound,?_⟩ zl).2
    rcases sg with e|e
    · rw [e,one_mul] at bound;rw [e,abs_of_nonpos (sub_nonpos.mpr bound.2)]
      linarith [lt_of_le_of_ne bound.1 (Ne.symm h)]
    · rw [e,neg_one_mul] at bound;rw [e,abs_of_nonneg (by linarith only [bound.2])]
      linarith [lt_of_le_of_ne (show inner ℝ z m≤0 by linarith only [bound.1]) h]
  refine ⟨neg,plane,?_⟩
  intro N normal K ck not0 along η ep
  apply uniform_material_normal_lines_over_any_compact_set_of_parallel_regular_blowdown_plaques s normal fine A reg hits off ck _ ep
  intro z zk zl
  have zr:z∈L\S:=⟨zl,fun zs=>(neg z zs (fun e=>not0 (e ▸ zk))).not_ge (along z zk).1⟩
  have f:=plane z zl (along z zk)
  exact ⟨zr,A.given_normal_eq_chart_sign zr central.1 (f.2.2.2 z zr rfl z (A.mem_leaf_self z))⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_genuine_regular_unit_offset_plane_excludes_every_noncore_singularity_from_its_whole_side_and_flattens_the_entire_inner_strip
