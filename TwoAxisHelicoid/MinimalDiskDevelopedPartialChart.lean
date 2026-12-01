import TwoAxisHelicoid.MinimalDiskDevelopedRegularEmbedding
import TwoAxisHelicoid.ActualNullDifferentialRegularity
import TwoAxisHelicoid.SmoothImmersionLeftInverse
import TwoAxisHelicoid.InjectiveLocalPartialChart
import TwoAxisHelicoid.Vendor.Plateau.Topology.Manifold.InverseFunction

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Metric Filter Function Manifold
open scoped Topology ContDiff Manifold

/-- A regular minimal parameter disk has a genuine smooth injective
developed chart. The original spatial immersion need not be injective. -/
theorem minimal_disk_actual_developed_partial_chart {X : ℂ → Fin 3 → ℝ} {a : ℂ} {R D r : ℝ}
    (Rp : 0<R) (Dp : 0≤D) (rp : 0<r) (room : (37/2*D)*r<R/2)
    (data : ∀ z∈ball a R,ContDiffAt ℝ ∞ X z ∧ Injective (fderiv ℝ X z) ∧
      coordinateMeanCurvature X z=0)
    (bound : ∀ z∈ball a R,unitCrossNormal (fderiv ℝ X z 1) (fderiv ℝ X z I) 2≤15/16)
    (lower : ∀ z∈ball a R,∀ v,‖v‖≤D*‖coordinateToEuclidean (fderiv ℝ X z v)‖) :
    ∃ (Φ : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ ℂ ∞) (G : ℂ → ℂ),
      Φ 0=a ∧ Φ.source=ball 0 r ∧ AnalyticOnNhd ℂ G (ball 0 r) ∧
      ∀ w∈ball 0 r,Φ w∈ball a (R/2) ∧ ‖G w‖≤6 ∧
        HasFDerivAt (X ∘ Φ) (nullRealDerivative (finiteGaussTriple (G w) 1)) w := by
  obtain ⟨s,G,center,injective,analytic,representation⟩ :=
    minimal_disk_actual_developed_regular_embedding Rp Dp rp room data bound lower
  have inside {w : ℂ} (hw : w∈ball 0 r) : s w∈ball a R :=
    ball_subset_ball (by linarith : R/2≤R) (representation w hw).1
  have derivative (w : ℂ) (hw : w∈ball 0 r) := (representation w hw).2.2.2.1
  have primitive := actual_finite_gauss_primitive_regular isOpen_ball analytic derivative
  have smooth (w : ℂ) (hw : w∈ball 0 r) : ContDiffAt ℝ ∞ s w :=
    contDiffAt_of_comp_immersion (data _ (inside hw)).1 (data _ (inside hw)).2.1
      (representation w hw).2.2.2.2.continuousAt (primitive.1 w hw).contDiffAt
  have regular (w : ℂ) (hw : w∈ball 0 r) : Injective (fderiv ℝ s w) := by
    intro v u equal
    apply (primitive.2.2 w hw).1
    rw [fderiv_comp w ((data _ (inside hw)).1.differentiableAt (by simp))
      (representation w hw).2.2.2.2]
    exact congrArg (fderiv ℝ X (s w)) equal
  let U : TopologicalSpace.Opens ℂ := ⟨ball 0 r,isOpen_ball⟩
  have localDiffeo : IsLocalDiffeomorphOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ s U := by
    rintro ⟨w,hw⟩
    apply DifferentialGeometry.Topology.isLocalDiffeomorphAt_of_contMDiffOn_of_isInvertible_mfderiv
      isOpen_ball hw (fun z hz => (smooth z hz).contMDiffAt.contMDiffWithinAt)
    rw [mfderiv_eq_fderiv]
    exact ⟨((fderiv ℝ s w).toLinearMap.linearEquivOfInjective (regular w hw) rfl).toContinuousLinearEquiv,rfl⟩
  refine ⟨injectiveLocalPartialChart U localDiffeo injective,G,center,rfl,analytic,?_⟩
  intro w hw
  exact ⟨(representation w hw).1,(representation w hw).2.1,derivative w hw⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.minimal_disk_actual_developed_partial_chart
