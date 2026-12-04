import TwoAxisHelicoid.PaperProjectionChartCone

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Metric Topology
open scoped NNReal ENNReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type*} [Countable ι]

private def sightLines (x : E) (S : Set E) : Set E :=
  (fun p : ℝ × E => x + p.1 • (p.2-x)) '' (univ ×ˢ S)

private theorem dimH_sightLines {S : Set E} (c : E) (U : ι → Set E)
    (F : ι → E →L[ℝ] ℝ) (K : ι → ℝ≥0) (cover : S \ {c} = ⋃ i, U i)
    (anti : ∀ i, AntilipschitzWith (K i) (fun p : U i => F i p.val)) (x : E) :
    dimH (sightLines x S) ≤ 2 := by
  let line := fun t : ℝ => x + t • (c-x)
  have sub : sightLines x S ⊆ range line ∪ ⋃ i, sightLines x (U i) := by
    rintro _ ⟨⟨t,y⟩,⟨_,hy⟩,rfl⟩
    by_cases eq : y = c
    · subst y; exact Or.inl ⟨t,rfl⟩
    · have mem : y ∈ S \ {c} := ⟨hy,eq⟩
      rw [cover] at mem
      obtain ⟨i,hi⟩ := mem_iUnion.mp mem
      exact Or.inr (mem_iUnion.mpr ⟨i,⟨(t,y),⟨mem_univ _,hi⟩,rfl⟩⟩)
  apply (dimH_mono sub).trans
  rw [dimH_union,dimH_iUnion]
  have diff : Differentiable ℝ line := by dsimp [line]; fun_prop
  exact max_le (diff.dimH_range_le.trans (by simp)) (iSup_le fun i =>
    dimH_lines_through_projected_piece x (U i) (F i) (anti i))

private theorem segment_avoids_of_outside_sightLines {x z : E} {S : Set E}
    (hx : x ∉ S) (hz : z ∉ sightLines x S) : segment ℝ x z ⊆ Sᶜ := by
  intro y hy hS
  rw [segment_eq_image'] at hy
  obtain ⟨t,_,rfl⟩ := hy
  have ne : t ≠ 0 := by
    rintro rfl
    exact hx (by simpa using hS)
  apply hz
  refine ⟨(t⁻¹, x + t • (z-x)),⟨mem_univ _,hS⟩,?_⟩
  change x + t⁻¹ • ((x + t • (z-x)) - x) = z
  simp [smul_smul,ne]

/-- Inside any open convex region in real dimension at least three, any two
regular points may be joined by two straight segments missing the full set,
including the exceptional point not covered by the real charts. -/
theorem regular_polygon_of_projection_cover {S : Set E} (c : E) (U : ι → Set E)
    (F : ι → E →L[ℝ] ℝ) (K : ι → ℝ≥0) (cover : S \ {c} = ⋃ i, U i)
    (anti : ∀ i, AntilipschitzWith (K i) (fun p : U i => F i p.val))
    (ambient : 2 < Module.finrank ℝ E) {V : Set E} (op : IsOpen V) (cv : Convex ℝ V)
    {x y : E} (hx : x ∈ V \ S) (hy : y ∈ V \ S) :
    ∃ z ∈ V \ S, segment ℝ x z ⊆ V \ S ∧ segment ℝ y z ⊆ V \ S := by
  have dense : Dense (sightLines x S ∪ sightLines y S)ᶜ := by
    apply dense_compl_of_dimH_lt_finrank
    rw [dimH_union]
    exact (max_le (dimH_sightLines c U F K cover anti x)
      (dimH_sightLines c U F K cover anti y)).trans_lt (by exact_mod_cast ambient)
  obtain ⟨z,free,hz⟩ := dense.exists_mem_open op ⟨x,hx.1⟩
  have sx := segment_avoids_of_outside_sightLines hx.2 (fun h => free (Or.inl h))
  have sy := segment_avoids_of_outside_sightLines hy.2 (fun h => free (Or.inr h))
  exact ⟨z,⟨hz,sx (right_mem_segment ℝ x z)⟩,
    fun v hv => ⟨cv.segment_subset hx.1 hz hv,sx hv⟩,
    fun v hv => ⟨cv.segment_subset hy.1 hz hv,sy hv⟩⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.regular_polygon_of_projection_cover
