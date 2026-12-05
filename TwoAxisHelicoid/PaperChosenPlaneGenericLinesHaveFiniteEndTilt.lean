import TwoAxisHelicoid.PaperDoubleLeafEqualsWholePlaneForChosenAxis
import TwoAxisHelicoid.PaperFiniteConjugateEndpointsInArbitraryNonfillableBlowdowns
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Metric Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace
/-- For a specified actual flat central normal, all eligible generic
sections of any single leaf are proper conjugate-parameter lines. A
finite missing endpoint is reached with arbitrarily small weighted tilt. -/
theorem raw_single_leaf_has_proper_slices_and_finite_end_tilt_for_a_chosen_plane
    (s:PaperSurface)
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    (shrinks:Tendsto a atTop (𝓝 0)) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular:∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ x∈L,∀ V∈𝓝 x,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ x∉L,∃ V∈𝓝 x,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    {N:s.carrier→E3}(nc:Continuous N)(un:∀q,‖N q‖=1)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    {n:E3}(fp:IsFlatBlowdownPlane A n 0){x:E3}(xr:x∈L\S)
    (single:∀y∈A.leaf x,¬HasDoubleNormalSheets s N a l S L y):
    letI:=(A.removableLeafChartCore finer regular xr).toTopologicalSpace
        ∃ h : FilledLeafExactConormal (A.leaf x) S, ∃ B : Set ℝ, B.Countable ∧
          ∀ c∉B, (∀ y∈S,inner ℝ y n≠c) → ∀ p : (fun q : RemovableLeafPoint (A.leaf x) S => inner ℝ q.position n) ⁻¹' {c},
            let D := connectedComponent p
            let v := fun q : D => surfaceCartesianEquiv n ⬝ᵥ h.primitive q.val.val
            IsOpenEmbedding v ∧ Convex ℝ (range v) ∧
              (∃ e : ℝ ≃ₜ D, IsClosedEmbedding (fun t => (e t).val.val.position) ∧ IsProperMap (fun t => (e t).val.val.position)) ∧
              (∀ b∈closure (range v), b∉range v → ∀ R ε δ : ℝ, 0<ε → 0<δ → ∃ q : D,
                |v q-b|<δ ∧ R < ‖q.val.val.position‖ ∧ (1+‖q.val.val.position‖) *
                  ‖coordinateToEuclidean (surfaceCartesianEquiv (h.normal q.val.val) ⨯₃ surfaceCartesianEquiv n)‖ < ε) :=by
  let C := A.removableLeafChartCore finer regular xr
  let _ := C.toTopologicalSpace
  let _ := (A.removableLeaf_connected_countable finer regular xr).1
  let _ := (A.removableLeaf_connected_countable finer regular xr).2.2
  have planes(y:E3)(d:HasDoubleNormalSheets s N a l S L y):A.leaf y={z:E3|inner ℝ z n=inner ℝ y n} \ S:=
    raw_double_point_leaf_is_full_level_of_prescribed_central_normal s finer shrinks A blowup regular hits outside nc un orth fp d
  obtain ⟨h,B,count,lines⟩ := A.single_filled_generic_physical_slices_away_from_singular_heights_are_proper_lines finer regular hits outside xr N nc un orth single shrinks n planes
  let m := surfaceCartesianEquiv n
  let u := fun q : RemovableLeafPoint (A.leaf x) S => inner ℝ q.position n
  let w := fun q => m ⬝ᵥ h.primitive q
  have same (q : RemovableLeafPoint (A.leaf x) S) : m ⬝ᵥ q.cartesian = u q := by
    rw [←disk_cartesian_inner]
    exact real_inner_comm q.position n
  have an := A.filled_leaf_actual_signed_height_pairs finer regular xr h m
  rw [funext same] at an
  obtain ⟨D,dc,coords⟩ := an.countable_exceptional_values
  refine ⟨h,B ∪ D,count.union dc,?_⟩
  intro c outside' away p K v
  obtain ⟨ve,conv,e,closedLine,proper⟩ := lines c (fun hc => outside' (Or.inl hc)) away p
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
  apply A.finite_end_of_true_conjugate_forces_weighted_tilt_collapse finer regular xr h m T j c cj _ _ ve conv physical
  · intro q
    exact (same (j q)).trans q.val.property
  · intro q
    rw [eq]
    exact coords c (fun hc => outside' (Or.inr hc)) (j q) q.val.property
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_single_leaf_has_proper_slices_and_finite_end_tilt_for_a_chosen_plane
