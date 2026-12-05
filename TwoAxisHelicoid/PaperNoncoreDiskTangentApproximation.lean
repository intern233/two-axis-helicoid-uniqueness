import TwoAxisHelicoid.PaperNoncoreOriginalCurvatureInCenteredBalls
import TwoAxisHelicoid.PaperTangentMarksOnOneControlledComponent
import TwoAxisHelicoid.PaperFiniteRadialTiltConformalEnd
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Manifold
open scoped Topology RealInnerProductSpace
/-- One connected family of actual marks on the same noncore component
approximates its tangent plane throughout every allowed subdisk. -/
theorem original_noncore_piece_has_large_flat_tangent_marks:
    ∃ε C:ℝ,0<ε ∧ ε≤1 ∧ 0<C ∧ ∀(s:PaperSurface)(core:s.carrier)
    {N:E3→E3},IsGeometricUnitNormalField s.image N→
    let X:=coordinateToEuclidean ∘ s.position
    ∃B:ℝ,0<B ∧ ∀R:ℝ,B≤R→∀p:s.carrier,p∉connectedComponentIn (X ⁻¹' ball 0 R) core→
      ∀r:ℝ,0<r→‖X p‖+4*r<ε*R→4*(C/R)*r≤1/4→
      ∃f:E3→s.carrier,f 0=p ∧ ContinuousOn f (ball 0 r) ∧ ∀u∈ball 0 r,inner ℝ u (N (X p))=0→
        f u∈connectedComponentIn (X ⁻¹' ball 0 R) p ∧ dist (X (f u)) (X p+u)≤16*(C/R)*‖u‖^2 ∧
        ‖N (X (f u))-N (X p)‖≤4*(C/R)*‖u‖ ∧ fixedNormalProjection (N (X p)) (X (f u)-X p)=u:=by
  obtain ⟨k,C,kp,cp,est⟩:=original_noncore_pieces_have_universal_center_curvature
  let ε:=min k 1
  have ep:0<ε:=lt_min kp zero_lt_one
  have e1:ε≤1:=min_le_right _ _
  refine ⟨ε,C,ep,e1,cp,?_⟩
  intro s core N normal X
  obtain ⟨B,bp,control⟩:=est s core
  obtain ⟨cn,un,perp⟩:=original_geometric_normal_in_physical_chart s rfl normal
  refine ⟨B,bp,?_⟩
  intro R large p noncore r rp room angle
  have pos:=bp.trans_le large
  let U:=X ⁻¹' closedBall (X p) (4*r)
  let V:=connectedComponentIn U p
  let W:=connectedComponentIn (X ⁻¹' ball 0 R) p
  have innerBound(q:s.carrier)(hq:q∈U):‖X q‖<ε*R:=by
    have b:dist (X q) (X p)≤4*r:=hq
    have tr:=dist_triangle (X q) (X p) 0
    simp only [dist_zero_right] at tr
    linarith only [tr,room,b]
  have incl:U⊆X ⁻¹' ball 0 R:=by
    intro q h
    rw [mem_preimage,mem_ball,dist_zero_right]
    exact (innerBound q h).trans_le (by simpa only [one_mul] using mul_le_mul_of_nonneg_right e1 pos.le)
  have vw:V⊆W:=connectedComponentIn_mono p incl
  have curvature(q:s.carrier)(hq:q∈V):surfaceCurvatureScale s.position q≤C/R:=by
    apply control R large q ((innerBound q (connectedComponentIn_subset U p hq)).trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) pos.le))
    intro inCore
    exact noncore (by rw [(connectedComponentIn_eq inCore).trans (connectedComponentIn_eq (vw hq)).symm];exact mem_connectedComponentIn (incl (by change dist (X p) (X p)≤4*r;rw [dist_self];positivity)))
  obtain ⟨f,f0,cont,data⟩:=one_component_curvature_gives_quadratically_flat_tangent_marks s.closedEmbedding s.regular_charts s.minimal cn un perp p (div_nonneg cp.le pos.le) rp angle curvature
  exact ⟨f,f0,cont,fun u hu tangent=>let h:=data u hu tangent;⟨vw h.1,h.2⟩⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.original_noncore_piece_has_large_flat_tangent_marks

