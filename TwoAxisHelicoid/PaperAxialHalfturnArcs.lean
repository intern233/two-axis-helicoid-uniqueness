import TwoAxisHelicoid.PaperAxialPlaneCircle
import Mathlib.Data.Nat.Bits

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Topology Metric Manifold InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

theorem thirdHalfturn_involutive (y:E3):halfTurnY_E3 (halfTurnY_E3 y)=y:=by
  change halfTurnY_E3 (halfTurnY_E3 (coordinateToEuclidean (fun i=>y i)))=coordinateToEuclidean (fun i=>y i)
  rw [halfTurnY_E3_coord,halfTurnY_E3_coord]
  congr 1
  ext i
  fin_cases i <;> simp [halfTurnY]

/-- The upper or lower half-circle, traversed either forward or backward.
The first Boolean reverses time and the second applies the spatial half-turn. -/
def axialHalfturnArc (R:ℝ) (back rot:Bool) : C(unitInterval,E3) :=
  let b:=axialPlaneCircle R 1
  let a:C(unitInterval,E3):=if back then ⟨b ∘ unitInterval.symm,b.continuous.comp unitInterval.continuous_symm⟩ else b
  if rot then ⟨halfTurnY_E3 ∘ a,halfTurnY_E3.continuous.comp a.continuous⟩ else a

theorem axialHalfturnArc_toggle (R:ℝ) (d r:Bool) (t:unitInterval):
    axialHalfturnArc R d (!r) t=halfTurnY_E3 (axialHalfturnArc R d r t):=by
  cases r <;> simp [axialHalfturnArc,thirdHalfturn_involutive]

theorem axialHalfturnArc_ends (R:ℝ) (d r:Bool) :
    axialHalfturnArc R d r 1=halfTurnY_E3 (axialHalfturnArc R d r 0):=by
  have base:axialPlaneCircle R 1 1=halfTurnY_E3 (axialPlaneCircle R 1 0):=
    axialPlaneCircle_halfturn R (by decide) 0 1 (by norm_num)
  cases d <;> cases r <;> simp [axialHalfturnArc,base,thirdHalfturn_involutive]

theorem axialHalfturnArc_avoids_origin {R:ℝ} (rp:0<R) (d r:Bool) (t:unitInterval):
    axialHalfturnArc R d r t≠0:=by
  cases d <;> cases r <;> simp [axialHalfturnArc,axialPlaneCircle_avoids_origin rp]

theorem axialHalfturnArc_horizontal (R:ℝ) (d r:Bool) (s:unitInterval) :
    inner ℝ (axialHalfturnArc R d r s) (coordinateToEuclidean ![0,1,0])=0:=by
  have fix:halfTurnY_E3 (coordinateToEuclidean ![0,1,0])=coordinateToEuclidean ![0,1,0]:=by
    rw [halfTurnY_E3_coord]
    congr 1
    ext i
    fin_cases i <;> norm_num [halfTurnY]
  have turn(y:E3):inner ℝ (halfTurnY_E3 y) (coordinateToEuclidean ![0,1,0])=inner ℝ y (coordinateToEuclidean ![0,1,0]):=by
    calc
      _=inner ℝ (halfTurnY_E3 y) (halfTurnY_E3 (coordinateToEuclidean ![0,1,0])):=by rw [fix]
      _=_:=halfTurnY_E3.inner_map_map _ _
  cases d <;> cases r
  · exact axialPlaneCircle_horizontal R 1 s
  · exact (turn _).trans (axialPlaneCircle_horizontal R 1 s)
  · exact axialPlaneCircle_horizontal R 1 (unitInterval.symm s)
  · exact (turn _).trans (axialPlaneCircle_horizontal R 1 (unitInterval.symm s))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.axialHalfturnArc_ends
#print axioms TwoAxisHelicoid.Paper.axialHalfturnArc_horizontal
