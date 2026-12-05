import TwoAxisHelicoid.PaperAnyNearlyHorizontalIntermediateChordInAnAnchoredGraphFrameHasControlledCurvature
import TwoAxisHelicoid.PaperOneOriginalCoreSimultaneouslyCarriesAnAnchoredMacroscopicGraphAndAllNearbySheets
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology ContDiff Manifold

/-- Once the frame is known to be nearly horizontal on the chord,
every point of the same or larger curvature within the macroscopic
graph is inside a fixed curvature-sized window of the marked center.
The constant depends only on the number of turns and its normalization. -/
theorem every_high_curvature_copy_on_a_nearly_horizontal_chord_lies_in_the_central_curvature_window :
    ∃η Q:ℝ,0<η ∧ η≤1/64 ∧ 0<Q ∧ ∀s:PaperSurface,∃B>0,∀{N:ℕ},2≤N → ∀c>0,∃T>0,∀a>0,∀q p:s.carrier,
    let X:=fun w:s.carrier=>a • coordinateToEuclidean (s.position w)
    let Y:=fun w:s.carrier=>a • s.position w
    let k:=surfaceCurvatureScale Y q
    ∀{L σ b:ℝ}(G:OriginalAnchoredBlowupGraph X Y q (c/k) L N σ b),
      let v:=G.T (Y p-Y q)
      let d:=dist (X p) (X q)
      0<k → k≤ surfaceCurvatureScale Y p → 0≤σ → σ≤η → 2*d<L → |v 2|≤η*d →
      a*B+Q*d≤‖X p‖ → d<T/k:=by
  obtain ⟨η,Q,ep,es,qp,all⟩:=any_nearly_horizontal_intermediate_original_chord_has_controlled_curvature
  refine ⟨η,Q,ep,es,qp,?_⟩
  intro s
  obtain ⟨B,bp,bounds⟩:=all s
  refine ⟨B,bp,?_⟩
  intro N turns c cp
  let T:=(1+(4+2*Real.pi*(N:ℝ))*c)/η
  have nn:0<4+2*Real.pi*(N:ℝ):=by positivity
  have tp:0<T:=div_pos (by positivity) ep
  refine ⟨T,tp,?_⟩
  intro a ap q p X Y k L σ b G v d kp more nonneg ss outer angle room
  by_contra! escaped
  have xd:0<d:=(div_pos tp kp).trans_le escaped
  have ek:T≤d*k:=(div_le_iff₀ kp).mp escaped
  have large:1+(4+2*Real.pi*(N:ℝ))*c≤d*k*η:=(div_le_iff₀ ep).mp ek
  have fits:(4+2*Real.pi*(N:ℝ))*(c/k)≤η*d:=by rw [←mul_div_assoc,div_le_iff₀ kp];nlinarith
  have lim:=bounds a ap q p G turns (div_pos cp kp) nonneg ss xd outer fits angle room
  have grow:=mul_le_mul_of_nonneg_left more (mul_nonneg ep.le xd.le)
  change η*d*surfaceCurvatureScale Y p<1 at lim
  nlinarith [mul_pos nn cp]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_high_curvature_copy_on_a_nearly_horizontal_chord_lies_in_the_central_curvature_window

