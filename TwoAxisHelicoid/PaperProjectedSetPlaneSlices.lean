import TwoAxisHelicoid.PaperLipschitzRealFiberSlicing
import Mathlib.Topology.MetricSpace.Lipschitz

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function MeasureTheory
open scoped NNReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem ae_countable_slice_of_projected_piece (U : Set E) (f h : E →L[ℝ] ℝ)
    {K : ℝ≥0} (anti : AntilipschitzWith K (fun u : U => f u.val)) :
    ∀ᵐ t : ℝ, (U ∩ h ⁻¹' {t}).Countable := by
  classical
  rcases U.eq_empty_or_nonempty with rfl | ne
  · simp
  let : Nonempty U := ne.to_subtype
  let project : U → ℝ := fun u => f u.val
  let point : ℝ → U := invFun project
  have inverse : LeftInverse point project := leftInverse_invFun anti.injective
  let value : ℝ → ℝ := fun r => h (point r).val
  have lip : LipschitzOnWith (‖h‖₊ * K) value (range project) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩
    change dist (h (point (project u)).val) (h (point (project v)).val) ≤ _
    rw [inverse u,inverse v]
    have ha := anti.le_mul_dist u v
    calc
      _ ≤ ‖h‖₊ * dist u.val v.val := h.lipschitzWith.dist_le_mul _ _
      _ ≤ _ := by
        rw [NNReal.coe_mul,mul_assoc]
        exact mul_le_mul_of_nonneg_left ha (by positivity)
  obtain ⟨g,glip,agree⟩ := lip.extend_real
  filter_upwards [ae_countable_real_lipschitz_fibers glip] with t small
  apply (small.image (fun r => (point r).val)).mono
  rintro y ⟨hy,ht⟩
  let u : U := ⟨y,hy⟩
  have equal : g (project u) = h y := by
    rw [← agree (mem_range_self u)]
    change h (point (project u)).val = h u.val
    rw [inverse u]
  exact ⟨project u, equal.trans ht,congrArg Subtype.val (inverse u)⟩

/-- For almost every height in any prescribed linear direction the entire
set meets the corresponding affine hyperplane in at most countably many
points. The countable charts need no measurability hypothesis. -/
theorem ae_countable_slices_of_projection_cover {ι : Type*} [Countable ι]
    {S : Set E} (c : E) (U : ι → Set E) (F : ι → E →L[ℝ] ℝ) (K : ι → ℝ≥0)
    (cover : S \ {c} = ⋃ i, U i)
    (anti : ∀ i, AntilipschitzWith (K i) (fun p : U i => F i p.val)) (h : E →L[ℝ] ℝ) :
    ∀ᵐ t : ℝ, (S ∩ h ⁻¹' {t}).Countable := by
  have all : ∀ᵐ t : ℝ, ∀ i, (U i ∩ h ⁻¹' {t}).Countable :=
    ae_all_iff.mpr fun i => ae_countable_slice_of_projected_piece (U i) (F i) h (anti i)
  filter_upwards [all] with t ht
  apply ((countable_singleton c).union (countable_iUnion ht)).mono
  rintro y ⟨hy,hv⟩
  by_cases eq : y = c
  · exact Or.inl eq
  · have hU : y ∈ S \ {c} := ⟨hy,eq⟩
    rw [cover] at hU
    obtain ⟨i,hi⟩ := mem_iUnion.mp hU
    exact Or.inr (mem_iUnion.mpr ⟨i,hi,hv⟩)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.ae_countable_slices_of_projection_cover
