import TwoAxisHelicoid.PaperRoundIdealCircleBoundaryContinuity
import TwoAxisHelicoid.PaperRealCoordinateOffTwoIdealEndpoints
import Mathlib.Topology.Order.DenselyOrdered
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Metric Filter Topology Complex
open scoped Topology

/-- Every neighborhood of a point of a nondegenerate proper connected subset of a
circle is also a neighborhood of a relative interior point of that same subset. -/
theorem every_mark_of_a_nontrivial_proper_connected_round_fiber_is_approached_from_its_interior
    {r:ℝ}(rp:0<r){F:Set ℂ}(conn:IsPreconnected F)(round:∀z∈F,‖z‖=r)
    (p w v:RoundEndIdealCircle r)(miss:(p:ℂ)∉F)(hw:(w:ℂ)∈F)(hv:(v:ℂ)∈F)(ne:w≠v)
    {V:Set ℂ}(nv:V∈𝓝 (w:ℂ)):
    ∃c:RoundEndIdealCircle r,V∈𝓝 (c:ℂ) ∧ {u:RoundEndIdealCircle r|(u:ℂ)∈F}∈𝓝 c:=by
  obtain ⟨O,sub,op,wo⟩:=_root_.mem_nhds_iff.mp nv
  have pin:(p:ℂ)≠0:=norm_pos_iff.mp (rp.trans_eq p.property.symm)
  have wn:(w:ℂ)≠p:=fun eq=>miss (eq ▸ hw)
  let f:=roundBoundaryReal (w:ℂ) p
  let g:=roundBoundaryRealInverse (w:ℂ) p
  obtain ⟨cg,fg,gf⟩:=round_boundary_real_coordinate_inverse pin wn (w.property.trans p.property.symm)
  have one(y:ℂ)(hy:y∈F):g (f y)=y ∧ ContinuousAt f y:=gf y ((round y hy).trans p.property.symm) (fun eq=>miss (eq ▸ hy))
  have distinct:f w≠f v:=fun eq=>ne (Subtype.ext ((one _ hw).1.symm.trans ((congrArg g eq).trans (one _ hv).1)))
  let J:=uIoo (f w) (f v)
  have openJ:IsOpen J:=isOpen_Ioo
  have closureJ:f w∈closure J:=by rw [show J=uIoo (f w) (f v) from rfl,closure_uIoo distinct];exact left_mem_uIcc
  have interval:uIcc (f w) (f v)⊆f '' F:=(conn.image f (fun y hy=>(one _ hy).2.continuousWithinAt)).ordConnected.uIcc_subset (mem_image_of_mem _ hw) (mem_image_of_mem _ hv)
  have pull:g ⁻¹' O∈𝓝 (f w):=cg.continuousAt.preimage_mem_nhds (by change O∈𝓝 (g (f w));rw [(one _ hw).1];exact op.mem_nhds wo)
  obtain ⟨t,ot,jt⟩:=mem_closure_iff_nhds.mp closureJ (g ⁻¹' O) pull
  let c:RoundEndIdealCircle r:=⟨g t,(fg t).1.trans p.property⟩
  refine ⟨c,mem_of_superset (op.mem_nhds ot) sub,?_⟩
  have ct:(c:ℂ)≠p:=(fg t).2.1
  have T:ContinuousAt (fun u:RoundEndIdealCircle r=>f (u:ℂ)) c:=((gf c (c.property.trans p.property.symm) ct).2).comp continuous_subtype_val.continuousAt
  have near:(fun u:RoundEndIdealCircle r=>f (u:ℂ)) ⁻¹' J∈𝓝 c:=T.preimage_mem_nhds (openJ.mem_nhds (by change f (g t)∈J;rw [show f (g t)=t from (fg t).2.2];exact jt))
  have away:{u:RoundEndIdealCircle r|(u:ℂ)≠p}∈𝓝 c:=continuous_subtype_val.continuousAt.preimage_mem_nhds (eventually_ne_nhds ct)
  filter_upwards [near,away] with u uj up
  obtain ⟨y,fy,eq⟩:=interval (uIoo_subset_uIcc_self uj)
  have id:y=(u:ℂ):=(one _ fy).1.symm.trans ((congrArg g eq).trans ((gf u (u.property.trans p.property.symm) up).1))
  exact id ▸ fy
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_mark_of_a_nontrivial_proper_connected_round_fiber_is_approached_from_its_interior
