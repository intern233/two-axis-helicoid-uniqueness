import TwoAxisHelicoid.PaperAllBlowdownsOfNonfillableEndsHaveProperConjugateLines
import TwoAxisHelicoid.PaperSignedHeightExceptionalValues
import TwoAxisHelicoid.PaperConjugateFiniteEndpointTiltCollapse
import TwoAxisHelicoid.PaperNoncompactifiableIsolatedBlowdownPlanes
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Metric Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- At every raw blowdown of an arbitrary original surface with
a noncompactifiable end, every nonhorizontal leaf admits a global physical conormal such that
at every finite endpoint of each regular horizontal component its weighted physical tilt
has lower limit zero along sequences escaping all spatial compact sets. -/
theorem raw_finite_conjugate_ends_of_arbitrary_nonfillable_blowdowns
    (s:PaperSurface) (a:ℕ→ℝ) (shrinks:Tendsto a atTop (𝓝 0))
    {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (blowup:∀ z∈S,∀ V∈𝓝 z,∀ B:ℝ,∀ᶠ n in atTop,∃ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V ∧ B<surfaceCurvatureScale (fun q=>a n • s.position q) p)
    (regular:∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ n in atTop,∀ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V → surfaceCurvatureScale (fun q=>a n • s.position q) p≤B)
    (hits:∀ z∈L,∀ V∈𝓝 z,∀ᶠ n in atTop,∃ p:s.carrier,a n • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ z∉L,∃ V∈𝓝 z,∀ᶠ n in atTop,∀ p:s.carrier,a n • coordinateToEuclidean (s.position p)∉V) 

    {M : Set E3} (hs : s.image = M) {N : E3 → E3} (normal : IsGeometricUnitNormalField M N)
    {T : ChartedSpace ℂ M} (induced : IsComplexStructureOf M N T)
    (noFill : letI := T
      ¬∃ U : ChartedSpace ℂ (OnePoint M), letI := U
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some : M → OnePoint M)) :
    ∃n:E3, ‖n‖=1 ∧ ∀ x∈L \ S,
      let E := {w:E3 | inner ℝ w n = inner ℝ x n} \ S
      A.leaf x ≠ E →
      ∀ xr : x∈L \ S,
        letI := (A.removableLeafChartCore finer regular xr).toTopologicalSpace
        ∃ h : FilledLeafExactConormal (A.leaf x) S, ∃ B : Set ℝ, B.Countable ∧
          ∀ c∉B, ∀ p : (fun q : RemovableLeafPoint (A.leaf x) S => inner ℝ q.position n) ⁻¹' {c},
            let D := connectedComponent p
            let v := fun q : D => surfaceCartesianEquiv n ⬝ᵥ h.primitive q.val.val
            IsOpenEmbedding v ∧ Convex ℝ (range v) ∧
              (∃ e : ℝ ≃ₜ D, IsClosedEmbedding (fun t => (e t).val.val.position) ∧ IsProperMap (fun t => (e t).val.val.position)) ∧
              (∀ b∈closure (range v), b∉range v → ∀ R ε δ : ℝ, 0<ε → 0<δ → ∃ q : D,
                |v q-b|<δ ∧ R < ‖q.val.val.position‖ ∧ (1+‖q.val.val.position‖) *
                  ‖coordinateToEuclidean (surfaceCartesianEquiv (h.normal q.val.val) ⨯₃ surfaceCartesianEquiv n)‖ < ε) := by
  obtain ⟨n,un,old⟩ := raw_nonfillable_ends_have_proper_conjugate_lines_on_every_nonhorizontal_leaf s a shrinks finer A blowup regular hits outside hs normal induced noFill
  refine ⟨n,un,?_⟩
  intro x xr E notplane proof
  let C := A.removableLeafChartCore finer regular proof
  let _ := C.toTopologicalSpace
  let _ := (A.removableLeaf_connected_countable finer regular proof).1
  let _ := (A.removableLeaf_connected_countable finer regular proof).2.2
  obtain ⟨h,B,count,lines⟩ := old x xr notplane proof
  let m := surfaceCartesianEquiv n
  let u := fun q : RemovableLeafPoint (A.leaf x) S => inner ℝ q.position n
  let w := fun q => m ⬝ᵥ h.primitive q
  have same (q : RemovableLeafPoint (A.leaf x) S) : m ⬝ᵥ q.cartesian = u q := by
    rw [←disk_cartesian_inner]
    exact real_inner_comm q.position n
  have an := A.filled_leaf_actual_signed_height_pairs finer regular proof h m
  rw [funext same] at an
  obtain ⟨D,dc,coords⟩ := an.countable_exceptional_values
  refine ⟨h,B ∪ D,count.union dc,?_⟩
  intro c outside' p K v
  obtain ⟨ve,conv,e,closedLine,proper⟩ := lines c (fun hc => outside' (Or.inl hc)) p
  refine ⟨ve,conv,⟨e,closedLine,proper⟩,?_⟩
  let T := connectedComponent p
  let j := fun q : T => q.val.val
  let _ : Nonempty T := ⟨⟨p,mem_connectedComponent⟩⟩
  have cj : Continuous j := continuous_subtype_val.comp continuous_subtype_val
  have physical : IsProperMap (RemovableLeafPoint.position ∘ j) := by
    have hp := proper.comp e.symm.isProperMap
    simpa only [Function.comp_def,Homeomorph.apply_symm_apply,j] using! hp
  have eq : (fun q : RemovableLeafPoint (A.leaf x) S => (m ⬝ᵥ q.cartesian,m ⬝ᵥ h.primitive q)) = (fun q => (u q,w q)) :=
    funext fun q => Prod.ext (same q) rfl
  apply A.finite_end_of_true_conjugate_forces_weighted_tilt_collapse finer regular proof h m T j c cj _ _ ve conv physical
  · intro q
    exact (same (j q)).trans q.val.property
  · intro q
    rw [eq]
    exact coords c (fun hc => outside' (Or.inr hc)) (j q) q.val.property
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_finite_conjugate_ends_of_arbitrary_nonfillable_blowdowns
