import TwoAxisHelicoid.PaperTwoConnectedMacroscopicComponentTracesReachTheSameSpherePoint
import TwoAxisHelicoid.PaperFirstMergerRegularNeckBelongsToCoreImmediatelyAboveThreshold
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Metric
open scoped Topology RealInnerProductSpace

/-- The traces of the two designated macroscopic arms can overlap strictly
inside the critical ball only on a raw singular point or a genuine double sheet. -/
theorem TwoArmFirstMergerContact.interior_overlap_forces_original_double_sheets
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}{D:FirstMergerRawBlowdown s core a}(C:TwoArmFirstMergerContact D)
    {y:E3}(left:y∈C.trace (fun _=>core))(right:y∈C.trace D.marks.point)(low:‖y‖<1)(off:y∉D.P)
    {N:E3→E3}(normal:IsGeometricUnitNormalField s.image N):
    HasDoubleNormalSheets s (N ∘ coordinateToEuclidean ∘ s.position) a D.l D.P D.L y:=by
  let Y:=fun (i:ℕ)(q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
  let b:=(1-‖y‖)/3
  have bp:0<b:=div_pos (sub_pos.mpr low) (by norm_num)
  have gy: y∈D.L:=
    ((C.both_compact_connected_traces_span_origin_and_common_sphere_contact _ (Or.inl rfl)).2.2.1 left).2
  obtain ⟨nc,unit,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  by_contra single
  obtain ⟨r,rp,patches⟩:=blowdown_single_sheet_all_nearby_points_preconnected_in_given_ball D.finer D.atlas
    ⟨gy,off⟩ (D.regular y off) D.hits D.outside _ nc unit orth single bp
  obtain ⟨i,⟨W,row,_,_,_⟩,small,⟨A,con,contains,controlled⟩,⟨_,⟨p,pComp,rfl⟩,pc⟩,⟨_,⟨q,qComp,rfl⟩,qc⟩⟩:=
    (C.windows.and (((C.vanishes.mono_left D.finer).eventually_lt_const bp).and (patches.and
      ((left (ball y r) (ball_mem_nhds y rp)).and (right (ball y r) (ball_mem_nhds y rp)))))).exists
  have sub:A⊆C.domain i:=by
    intro w hw
    rw [row];apply W.includes
    apply mem_ball_zero_iff.mpr
    have tri:=dist_triangle (Y i w) y 0
    rw [dist_zero_right,dist_zero_right] at tri
    have bound:dist (Y i w) y<b:=controlled w hw
    dsimp [b] at small bound
    linarith only [tri,small,bound,low]
  have qIn:q∈connectedComponentIn (C.domain i) p:=con.subset_connectedComponentIn (contains _ pc) sub (contains _ qc)
  have equal:connectedComponentIn (C.domain i) core=connectedComponentIn (C.domain i) (D.marks.point i):=
    (connectedComponentIn_eq pComp).trans ((connectedComponentIn_eq qIn).trans (connectedComponentIn_eq qComp).symm)
  have seed:D.marks.point i∈connectedComponentIn (C.domain i) core:=by
    rw [equal]
    exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp ⟨q,qComp⟩)
  exact W.separate (by rwa [←row])
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.TwoArmFirstMergerContact.interior_overlap_forces_original_double_sheets
