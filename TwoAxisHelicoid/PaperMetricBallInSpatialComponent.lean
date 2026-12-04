import TwoAxisHelicoid.PaperFilledFiniteIntrinsicEnd
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology

theorem intrinsic_closed_ball_in_spatial_component {T:Type*} [MetricSpace T] (X:T→E3)
    (short:∀ q:T,∀ r:ℝ,0<r → IsPreconnected (ball q r))
    (lip:∀ p q,dist (X p) (X q)≤dist p q) (o:E3) (ρ:ℝ) (c q:T)
    (qc:q∈connectedComponentIn (X ⁻¹' ball o ρ) c) {R:ℝ} (rp:0<R) (inside:dist (X q) o+R<ρ) :
    closedBall q R⊆connectedComponentIn (X ⁻¹' ball o ρ) c := by
  let r:=(ρ-dist (X q) o+R)/2
  have lt:R<r:=by dsimp [r];linarith
  have room:dist (X q) o+r<ρ:=by dsimp [r];linarith
  have inc:ball q r⊆X ⁻¹' ball o ρ:=by
    intro v hv
    change dist (X v) o<ρ
    linarith only [dist_triangle (X v) (X q) o,lip v q,show dist v q<r from hv,room]
  rw [connectedComponentIn_eq qc]
  exact (closedBall_subset_ball lt).trans ((short q r (rp.trans lt)).subset_connectedComponentIn (mem_ball_self (rp.trans lt)) inc)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.intrinsic_closed_ball_in_spatial_component
