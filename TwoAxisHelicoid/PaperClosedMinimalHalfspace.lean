import TwoAxisHelicoid.PaperLogGraphFirstContact
import TwoAxisHelicoid.PaperStrictGraphBarrierContact

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Filter Topology InnerProductSpace
open scoped Topology

/-- A closed regular minimal set strictly on one side of the plane stays a
positive distance from it. Only one actual plaque per point is needed. -/
theorem closed_positive_minimal_set_has_height_gap {F:Set (Fin 3→ℝ)} (cl:IsClosed F)
    (positive:∀q∈F,0<q 2)
    (plaque:∀q∈F,∃ (Y:ℂ→Fin 3→ℝ) (z:ℂ),Y z=q ∧ (∀ᶠ w in 𝓝 z,Y w∈F) ∧
      (∀j,HarmonicAt (fun w=>Y w j) z) ∧ ConformalCoordinateDerivatives Y z ∧
      Injective (fderiv ℝ Y z)) :
    ∃ b:ℝ,0<b ∧ ∀q∈F,b≤q 2:=by
  by_contra! low
  obtain ⟨ε,ep,small,q,qf,qr,hmin⟩:=closed_set_above_zero_has_log_graph_contact cl positive low
  obtain ⟨Y,z,yq,inside,harm,conf,im⟩:=plaque q qf
  have ay:AnalyticAt ℝ Y z:=analyticAt_pi_iff.mpr fun j=>_root_.HarmonicAt.analyticAt (harm j)
  have t:Tendsto Y (𝓝 z) (𝓝[F] q):=tendsto_nhdsWithin_iff.mpr ⟨yq ▸ ay.continuousAt,inside⟩
  let P:=spatialGraphProjection 0 1
  have r:2<(P (Y z)).re^2+(P (Y z)).im^2:=by rw [yq]; exact qr
  have qp:0<cylinderLogArgument (P (Y z)):=by dsimp only [cylinderLogArgument];linarith
  apply strict_graph_barrier_no_minimum harm conf im (cylinderLogGraph_analytic ε qp) (cylinderLogGraph_operator_pos ep small r.le)
  have same (w:ℂ):immersionGraphDifference Y (cylinderLogGraph ε) w=
      Y w 2+ε*Real.log (horizontalRadiusSq (Y w)-1):=by
    change Y w 2-(-ε*Real.log ((Y w 0)^2+(Y w 1)^2-1))=Y w 2+ε*Real.log ((Y w 0)^2+(Y w 1)^2-1)
    ring
  change ∀ᶠ w in 𝓝 z, _≤_
  simp only [same,yq]
  exact t.eventually hmin

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.closed_positive_minimal_set_has_height_gap

