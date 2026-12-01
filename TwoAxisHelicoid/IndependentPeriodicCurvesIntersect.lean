import TwoAxisHelicoid.PeriodicCurveBoundedDrift
import TwoAxisHelicoid.TorusClosedCoverLifts

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Topology Function Complex

/-- Two continuous plane curves with independent actual period vectors
must intersect. No embedding, intersection number, or homology encoding
is assumed; the proof is the planar intermediate-value theorem. -/
theorem independent_periodic_plane_curves_intersect
    (ξ η : ℝ → ℂ) (continuousξ : Continuous ξ) (continuousη : Continuous η)
    (v w : ℂ) (periodξ : ∀ t, ξ (t+1)=ξ t+v) (periodη : ∀ t, η (t+1)=η t+w)
    (independent : LinearIndependent ℝ ![v,w]) : ∃ a b : ℝ, ξ a=η b := by
  let L : PeriodPair := ⟨v,w,independent⟩
  let a : ℂ → ℝ := fun z => L.basis.repr z 0
  let b : ℂ → ℝ := fun z => L.basis.repr z 1
  have ca : Continuous a := (L.basis.coord 0).continuous_of_finiteDimensional
  have cb : Continuous b := (L.basis.coord 1).continuous_of_finiteDimensional
  have reconstruction (z : ℂ) : a z • v+b z • w=z := by
    simpa only [Fin.sum_univ_two,PeriodPair.basis_zero,PeriodPair.basis_one] using L.basis.sum_repr z
  obtain ⟨B,boundξ⟩ := periodic_complex_curve_has_bounded_drift ξ continuousξ v periodξ
  obtain ⟨C,boundη⟩ := periodic_complex_curve_has_bounded_drift η continuousη w periodη
  let displacement : ℂ → ℂ := fun z => z-(ξ (a z)-η (-b z))
  have continuousD : Continuous displacement := continuous_id.sub
    ((continuousξ.comp ca).sub (continuousη.comp cb.neg))
  have bound (z : ℂ) : ‖displacement z‖≤B+C := by
    have formula : displacement z= -(ξ (a z)-a z • v)+(η (-b z)-(-b z) • w) := by
      dsimp only [displacement]
      rw [neg_smul]
      linear_combination -(reconstruction z)
    rw [formula]
    calc
      ‖-(ξ (a z)-a z • v)+(η (-b z)-(-b z) • w)‖ ≤
          ‖-(ξ (a z)-a z • v)‖+‖η (-b z)-(-b z) • w‖ := norm_add_le _ _
      _ ≤ B+C := by rw [norm_neg]; exact add_le_add (boundξ _) (boundη _)
  obtain ⟨z,equal⟩ := bounded_plane_displacement_surjective continuousD ⟨B+C,bound⟩ 0
  refine ⟨a z,-b z,?_⟩
  change z-(z-(ξ (a z)-η (-b z)))=0 at equal
  exact sub_eq_zero.mp (by simpa only [sub_sub_cancel] using equal)

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.independent_periodic_plane_curves_intersect
