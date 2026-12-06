import TwoAxisHelicoid.PaperTheSquaredAndCubedPositiveTruncationsOfARealHeightAreContinuouslyDifferentiableWithExplicitDerivativesAtTheTrueCutLevel
import Mathlib.Topology.Maps.Proper.Basic
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology
/-- On an actual component the raised floor stays away from every missing
projection point. Properness of the joint position and a local physical
upper height bound suffice, including when the phase boundary is singular. -/
theorem above_a_raised_height_floor_a_true_original_component_has_no_projected_accumulation_at_any_missing_interior_point_of_its_projection
    {M:Type*}[TopologicalSpace M](P:M→ℂ)(h:M→ℝ)(pc:Continuous P)
    (proper:IsProperMap (fun p:M=>(P p,h p))){U:Set ℂ}(b d:ℝ)(raised:b<d)
    (p:M)(pIn:P p∈U ∧ b<h p):
    let S:={q:M|P q∈U ∧ b<h q}
    let C:=connectedComponentIn S p
    (∀z∈U,∃R>0,∃T:ℝ,∀q∈C,P q∈ball z R → h q≤T) →
    ∀z∈U,z∉P '' C → ∀ᶠ w in 𝓝 z,∀q∈C,P q=w → h q≤d:=by
  classical
  intro S C cap z zu missing
  obtain ⟨R,rp,T,up⟩:=cap z zu
  let r:=R/2
  have rpos:0<r:=half_pos rp
  have rimr:r<R:=half_lt_self rp
  let pS:S:=⟨p,pIn⟩
  obtain ⟨A,closedA,ext⟩:=Topology.IsInducing.subtypeVal.isClosed_iff.mp (isClosed_connectedComponent (x:=pS))
  have same(q:M)(qs:q∈S):q∈A ↔ q∈C:=by
    have law:(⟨q,qs⟩:S)∈(Subtype.val:S→M) ⁻¹' A ↔ (⟨q,qs⟩:S)∈connectedComponent pS:=by rw [ext]
    rw [show C=(Subtype.val:S→M) '' connectedComponent pS from connectedComponentIn_eq_image (show p∈S from pIn)]
    exact law.trans ⟨fun qr=>⟨⟨q,qs⟩,qr,rfl⟩,by rintro ⟨y,yc,eq⟩; have e:y=⟨q,qs⟩:=Subtype.ext eq;exact e ▸ yc⟩
  let K:=((fun q:M=>(P q,h q)) ⁻¹' (closedBall z r ×ˢ Icc d T)) ∩ A
  have ck:IsCompact K:=(proper.isCompact_preimage ((isCompact_closedBall _ _).prod isCompact_Icc)).inter_right closedA
  have out:z∉P '' K:=by
    rintro ⟨q,⟨qk,qa⟩,qz⟩
    have high:d≤h q:=qk.2.1
    have qs:q∈S:=⟨qz ▸ zu,raised.trans_le high⟩
    exact missing ⟨q,(same q qs).mp qa,qz⟩
  have away:=((ck.image pc).isClosed.isOpen_compl.mem_nhds out)
  filter_upwards [away,ball_mem_nhds z rpos] with w wk wr q qc eq
  by_contra! high
  apply wk
  have qsmall:dist (P q) z<r:=eq ▸ wr
  have qs:q∈S:=connectedComponentIn_subset S p qc
  exact ⟨q,⟨⟨qsmall.le,high.le,up q qc (qsmall.trans rimr)⟩,(same q qs).mpr qc⟩,eq⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.above_a_raised_height_floor_a_true_original_component_has_no_projected_accumulation_at_any_missing_interior_point_of_its_projection
