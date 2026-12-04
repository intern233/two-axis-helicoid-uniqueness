import TwoAxisHelicoid.PaperSpinArbitraryCoordinatePull
import TwoAxisHelicoid.PaperSpinMarkedRealDiffeomorphism

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Filter Set Topology Metric Bundle
open scoped Manifold ContDiff Topology SmoothPlanarSpin
local notation "Cp" => 𝓘(ℂ,ℂ)
local notation "Rp" => 𝓘(ℝ,ℂ)
set_option maxHeartbeats 650000
attribute [local irreducible] SpinPhysicalChartWindow.plane spinCenteredPlaneChart

variable {X Z:Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold Cp ω X] [TopologicalSpace Z]
    {F:X→Z} (S:SpinMarkedHolomorphicCover F) (src:∀ x,SpinReferenceAnalytic (S.patch x).src)

theorem SpinReferenceAnalytic.maximal {e:OpenPartialHomeomorph X ℂ} (h:SpinReferenceAnalytic e) :
    e∈IsManifold.maximalAtlas Cp ω X :=
  e.mem_maximalAtlas_of_contMDiffOn (fun x hx=>(h.forward x hx).contMDiffWithinAt) (fun z hz=>(h.inverse z hz).contMDiffWithinAt)

include src in
/-- In the moving atlas the coefficient of the projected old covector is
exactly the old coefficient times the complex-linear derivative of the
inverse physical coordinate. This identifies the algebraic normalizer with the
actual transported spin square on the true complex surface at time t. -/
theorem SpinMarkedHolomorphicCover.physical_spin_coefficient (j:X) {p:ℝ} (W:SpinPhysicalChartWindow (S.patch j) p)
    (t:Icc (0:ℝ) 1) (ht:t.1∈W.time) (η:∀ x:X,SurfaceCanonicalFiber x)
    (z:ℂ) (hz:z∈ball 0 (2*W.radius)) :
    let u:W.time:=⟨t.1,ht⟩
    let e:OpenPartialHomeomorph (S.Fiber t) ℂ:=W.chart u
    nativePunctureFormCoefficient (fun y=>spinMarkCotangentPull (S.forget t) y (η (S.forget t y))) e z =
      nativePunctureFormCoefficient η (S.patch j).src ((W.plane u).symm z) * spinMarkDz (fderiv ℝ (W.plane u).symm z) := by
  intro u e
  let d:=(S.patch j).src
  have inD (w:ℂ) (hw:w∈ball 0 (2*W.radius)) : (W.plane u).symm w∈d.target:=by
    unfold SpinPhysicalChartWindow.plane
    exact (W.inverse_valid u w (ball_subset_closedBall hw)).1
  have mem:e∈IsManifold.maximalAtlas Cp ω (S.Fiber t):=
    IsManifold.subset_maximalAtlas (show S.member t.1 e from ⟨j,p,W,ht,rfl⟩)
  have hy:S.forget t (e.symm z)∈d.source:=d.map_target (inD z hz)
  have eq (w:ℂ) (hw:w∈ball 0 (2*W.radius)) : d (S.forget t (e.symm w))=(W.plane u).symm w :=
    d.right_inv (inD w hw)
  have germ : (d ∘ S.forget t ∘ e.symm : ℂ→ℂ)=ᶠ[𝓝 z] (W.plane u).symm := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw using eq w hw
  have form:=spinMark_pull_arbitrary_charts (S.forget t) e d mem (src j).maximal z hz hy
    ((S.forget_smooth src t).mdifferentiable (by simp) (e.symm z)) η
  rw [eq z hz,germ.fderiv_eq (𝕜:=ℝ)] at form
  exact form

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinMarkedHolomorphicCover.physical_spin_coefficient
