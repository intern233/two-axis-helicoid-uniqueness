import TwoAxisHelicoid.PaperLocalToGlobalNullSpin
import TwoAxisHelicoid.PaperEmbeddedCurveTurning
import TwoAxisHelicoid.CircleSquareCover
noncomputable section
namespace TwoAxisHelicoid.Paper.SmoothPlanarSpin
open Set Topology CategoryTheory Complex
open scoped Topology

private theorem spinCircleAntipodeFree (z : Circle) : circleAntipode z ≠ z := by
  intro he
  have eq : -(z:ℂ) = (z:ℂ) := congrArg (fun x : Circle => (x:ℂ)) he
  exact Circle.coe_ne_zero z (by linear_combination -(1/2:ℂ) * eq)

def actualCircleSquareParity : geometricSingularH1 Circle ⟶ spinCoefficient :=
  doubleCoverMonodromyH1 (fun z : Circle => z^2) circle_square_isCoveringMap circle_square_surjective
    spinCircleAntipodeFree circle_square_fibers

theorem actualCircleSquareParity_eq_winding (w : C(unitInterval,Circle)) (hw : w 1=w 0) :
    actualCircleSquareParity (geometricLoopHomologyClass (circleLoopPath w hw)) =
      (circleLoopWinding w hw : ZMod 2) := by
  classical
  let p := circleLoopPath w hw
  obtain ⟨a,ha⟩ := circle_square_surjective (w 0)
  let h := circle_square_isCoveringMap
  let g : C(unitInterval,Circle) := h.liftPath p a ha.symm
  have hg (t : unitInterval) : (g t)^2 = w t := congrFun (h.liftPath_lifts p a ha.symm) t
  have eval := doubleCoverMonodromyH1_loop (fun z : Circle => z^2) h circle_square_surjective
    spinCircleAntipodeFree circle_square_fibers p g hg
  change actualCircleSquareParity (geometricLoopHomologyClass p) = _ at eval
  rw [eval]
  by_cases endpts : g 1 = g 0
  · have even := (circleLoopWinding_even_iff_square_lift w hw).mpr ⟨g,hg,endpts⟩
    rw [ZMod.intCast_eq_zero_iff_even.mpr even]
    simp [doubleCoverFiberDiff,endpts]
  · have odd : (circleLoopWinding w hw : ZMod 2) = 1 := by
      apply (zmod_two_cases _).resolve_left
      intro z
      obtain ⟨v,hv,closed⟩ := (circleLoopWinding_even_iff_square_lift w hw).mp (ZMod.intCast_eq_zero_iff_even.mp z)
      have value := doubleCoverMonodromyH1_loop (fun s : Circle => s^2) h circle_square_surjective
        spinCircleAntipodeFree circle_square_fibers p v hv
      change actualCircleSquareParity (geometricLoopHomologyClass p) = _ at value
      have fals := eval.symm.trans value
      simp [doubleCoverFiberDiff,closed,endpts] at fals
    simp [doubleCoverFiberDiff,endpts,odd]

theorem singular_direction_class_of_simple_planar_loop {γ : ℝ → ℂ} (hγ : ContDiff ℝ 1 γ)
    (hp : Function.Periodic γ 1) (hr : ∀ t,deriv γ t ≠ 0)
    (hi : ∀ t h : ℝ,h ∈ Ioo (0:ℝ) 1 → γ (t+h) ≠ γ t) :
    let p := circleLoopPath (regularCurveDirection γ hγ hr)
      (regularCurveDirection_closed hγ (ω:=0) (by simpa using hp) hr)
    actualCircleSquareParity (geometricLoopHomologyClass p) = 1 ∧ geometricLoopHomologyClass p ≠ 0 := by
  intro p
  have parity : actualCircleSquareParity (geometricLoopHomologyClass p) = 1 :=
    (actualCircleSquareParity_eq_winding _ _).trans (planar_embedded_tangent_winding_odd hγ hp hr hi)
  refine ⟨parity,fun h => ?_⟩
  rw [h,map_zero] at parity
  exact zero_ne_one parity

end TwoAxisHelicoid.Paper.SmoothPlanarSpin
#print axioms TwoAxisHelicoid.Paper.SmoothPlanarSpin.singular_direction_class_of_simple_planar_loop
