import TwoAxisHelicoid.PaperTheFlatMaterialHeightsJustInsideEitherRegularFaceHoldInEveryPrescribedGenuineNormalOrientation
import TwoAxisHelicoid.PaperParallelRegularBlowdownPlaquesControlAllMaterialNormalLinesOnEveryCompactSubsetOfTheirRegion
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace
/-- Toward the central plane, every supported height in the closed strip near
the offset face is a full regular flat leaf wherever the singular heights
are uniformly separated. Original normal lines converge in each compact window. -/
theorem an_inner_strip_near_a_signed_unit_flat_face_has_only_flat_regular_material_and_uniform_original_normal_lines
    (s:PaperSurface){a:ℕ→ℝ}{l:Ultrafilter ℕ}(fine:(l:Filter ℕ)≤atTop)(sh:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧ B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (reg:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V→surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (off:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {m:E3}{σ δ:ℝ}(sg:σ=1 ∨ σ= -1)(central:IsFlatBlowdownPlane A m 0)(face:IsFlatBlowdownPlane A m σ)
    (free:∀v∈S,δ≤|inner ℝ v m-σ|):
    let strip:={z:E3|σ*inner ℝ z m∈Icc (0:ℝ) 1 ∧ |inner ℝ z m-σ|<δ}
    (∀z∈strip,z∈L→z∉S ∧ IsFlatBlowdownPlane A m (inner ℝ z m)) ∧
    ∀{N:E3→E3},IsGeometricUnitNormalField s.image N→∀K:Set E3,IsCompact K→K⊆strip→∀ε>0,
      ∀ᶠ i in (l:Filter ℕ),∀q:s.carrier,a i • coordinateToEuclidean (s.position q)∈K→
      ‖N (coordinateToEuclidean (s.position q))-m‖<ε ∨ ‖N (coordinateToEuclidean (s.position q))+m‖<ε:=by
  intro strip
  have law:=any_chosen_genuine_normal_has_flat_material_heights_inside_either_singularity_free_face s fine sh A blow reg hits off central
  have full(z:E3)(incl:z∈strip)(zl:z∈L):z∉S ∧ IsFlatBlowdownPlane A m (inner ℝ z m):=by
    obtain ⟨bound,near⟩:=incl
    refine ⟨fun zs=>near.not_ge (free z zs),?_⟩
    by_cases at0:inner ℝ z m=0
    · rw [at0];exact central
    by_cases atσ:inner ℝ z m=σ
    · rw [atσ];exact face
    rcases sg with p|p
    · subst σ
      simp only [one_mul] at bound
      exact law 0 1 1 δ central face (Or.inr rfl) free z zl ⟨lt_of_le_of_ne bound.1 (Ne.symm at0),lt_of_le_of_ne bound.2 atσ⟩ near
    · subst σ
      simp only [neg_one_mul] at bound
      have lo: -1 < inner ℝ z m:=lt_of_le_of_ne (by linarith only [bound.2]) (Ne.symm atσ)
      have hi:inner ℝ z m<0:=lt_of_le_of_ne (by linarith only [bound.1]) at0
      exact law (-1) 0 (-1) δ face central (Or.inl rfl) free z zl ⟨lo,hi⟩ near
  refine ⟨full,?_⟩
  intro N normal K ck sub ε ep
  apply uniform_material_normal_lines_over_any_compact_set_of_parallel_regular_blowdown_plaques s normal fine A reg hits off ck _ ep
  intro z zk zl
  obtain ⟨ns,f⟩:=full z (sub zk) zl
  have rz:z∈L\S:=⟨zl,ns⟩
  exact ⟨rz,A.given_normal_eq_chart_sign rz central.1 (f.2.2.2 z rz rfl z (A.mem_leaf_self z))⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.an_inner_strip_near_a_signed_unit_flat_face_has_only_flat_regular_material_and_uniform_original_normal_lines
