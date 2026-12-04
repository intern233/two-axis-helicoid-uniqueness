import TwoAxisHelicoid.PaperPhysicalConjugateParametrizedLineSpeed
import TwoAxisHelicoid.PaperLogarithmicRadialSpeedEstimate
noncomputable section
namespace TwoAxisHelicoid.Paper
open Matrix Filter Metric Set Function Topology
open scoped Topology ContDiff RealInnerProductSpace

/-- A lower bound on spatially weighted tilt along a proper level chart
bounds radial growth by the actual differences of conjugate height. -/
theorem BlowdownRegularAtlas.radial_growth_controlled_by_genuine_conjugate_on_a_level
    {s : PaperSurface} {a : ℕ → ℝ} {l : Ultrafilter ℕ} (finer : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (regular : ∀ y ∉ S, ∃ V ∈ 𝓝 y, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    {x : E3} (xr : x ∈ L \ S) :
    letI := (A.removableLeafChartCore finer regular xr).toTopologicalSpace
    ∀ h : FilledLeafExactConormal (A.leaf x) S, ∀ m : RawSpatialCoordinates,
      let heights := fun q => (m ⬝ᵥ RemovableLeafPoint.cartesian q,m ⬝ᵥ h.primitive q)
      ∀ (T : Type) [TopologicalSpace T] [Nonempty T] (j : T → RemovableLeafPoint (A.leaf x) S) (c : ℝ),
        Continuous j → (∀ q, (heights (j q)).1 = c) → (∀ q, IsLocalHomeomorphOn heights {j q}) →
        let v := fun q => (heights (j q)).2
        IsOpenEmbedding v → Convex ℝ (range v) → ∀ ε : ℝ, 0 < ε →
          (∀ q, ε ≤ (1 + ‖(j q).position‖) * ‖coordinateToEuclidean (surfaceCartesianEquiv (h.normal (j q)) ⨯₃ m)‖) →
          ∀ q w, |Real.log (1 + ‖(j w).position‖^2) - Real.log (1 + ‖(j q).position‖^2)| ≤
            (4/ε) * |v w-v q| := by
  let C := A.removableLeafChartCore finer regular xr
  let _ := C.toTopologicalSpace
  intro h m heights T _ _ j c cj level reg v ve convex ε ep angle q w
  let e := ve.toOpenPartialHomeomorph v
  let γ := j ∘ e.symm
  let Y := RemovableLeafPoint.position ∘ γ
  have data (t : ℝ) (ht : t∈range v) : DifferentiableAt ℝ Y t ∧ ε * ‖deriv Y t‖ ≤ 1+‖Y t‖ := by
    have tg : t∈e.target := by rwa [show e.target = range v from ve.toOpenPartialHomeomorph_target v]
    have near : ∀ᶠ b in 𝓝 t, heights (γ b) = (c,b) := by
      filter_upwards [ve.isOpen_range.mem_nhds ht] with b hb
      exact Prod.ext (level _) (ve.toOpenPartialHomeomorph_right_inv v hb)
    have cg : ContinuousAt γ t := cj.continuousAt.comp (e.symm.continuousAt tg)
    obtain ⟨smooth,speed⟩ := A.true_velocity_in_conjugate_height_on_an_actual_slice finer regular xr h m γ t c cg (reg _) near
    refine ⟨smooth.differentiableAt (by simp),?_⟩
    have bound := mul_le_mul_of_nonneg_right (angle (e.symm t)) (norm_nonneg (deriv Y t))
    have one : ‖coordinateToEuclidean (surfaceCartesianEquiv (h.normal (γ t)) ⨯₃ m)‖ * ‖deriv Y t‖ = 1 := speed
    calc
      _ ≤ (1+‖Y t‖) * ‖coordinateToEuclidean (surfaceCartesianEquiv (h.normal (γ t)) ⨯₃ m)‖ * ‖deriv Y t‖ := bound
      _ = _ := by rw [mul_assoc,one,mul_one]
  have bound := log_radial_height_interval_estimate convex ep (fun t ht => (data t ht).1)
    (fun t ht => (data t ht).2) (v q) (mem_range_self q) (v w) (mem_range_self w)
  simpa only [Y,γ,e,Function.comp_apply,ve.toOpenPartialHomeomorph_left_inv] using bound
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.radial_growth_controlled_by_genuine_conjugate_on_a_level
