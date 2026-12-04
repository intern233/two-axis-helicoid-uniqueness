import TwoAxisHelicoid.PaperRawAllHeightLevels
import TwoAxisHelicoid.ExteriorHeightEscape
import TwoAxisHelicoid.PaperHeightEndComponents

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric
open scoped Topology

/-- In every physical frame, every height occurs on one connected tail
outside any prescribed compact set, including at critical values. -/
theorem PaperSurface.all_heights_on_connected_tail (s:PaperSurface) (F:HelicoidSpatialFrame)
    (K:Set s.carrier) (ck:IsCompact K) :
    ∃ U:Set s.carrier, IsPreconnected U ∧ IsCompact Uᶜ ∧ Disjoint U K ∧
      (fun p=>F.homeo (s.position p) 2) '' U=univ:=by
  obtain ⟨N,tN,two,comp,_,⟨S⟩,p,⟨e⟩⟩:=s.finite_one_end
  obtain ⟨U,conn,cc,dis⟩:=homeomorphic_punctured_surface_connected_tails p e K ck
  let H:=fun p=>F.homeo (s.position p) 2
  have cont:Continuous H:=(continuous_apply 2).comp (s.transport F).closedEmbedding.continuous
  have cH:=cc.image cont
  obtain ⟨l,lo⟩:=cH.bddBelow
  obtain ⟨u,hi⟩:=cH.bddAbove
  refine ⟨U,conn,cc,dis,eq_univ_of_forall (fun a=>?_)⟩
  obtain ⟨x,hx⟩:=s.frame_height_surjective F (min l a-1)
  obtain ⟨y,hy⟩:=s.frame_height_surjective F (max u a+1)
  change H x=min l a-1 at hx
  change H y=max u a+1 at hy
  have xu:x∈U:=by
    by_contra xn
    have:=lo (mem_image_of_mem H (show x∈Uᶜ from xn))
    linarith [min_le_left l a]
  have yu:y∈U:=by
    by_contra yn
    have:=hi (mem_image_of_mem H (show y∈Uᶜ from yn))
    linarith [le_max_left u a]
  exact conn.intermediate_value xu yu cont.continuousOn
    ⟨by linarith [min_le_right l a],by linarith [le_max_right u a]⟩

/-- No level set of a physical height is compact in the unmarked surface. -/
theorem PaperSurface.height_fiber_not_compact (s:PaperSurface) (F:HelicoidSpatialFrame) (a:ℝ) :
    ¬ IsCompact ((fun p:s.carrier=>F.homeo (s.position p) 2) ⁻¹' {a}) :=by
  intro compact
  obtain ⟨U,_,_,away,onto⟩:=s.all_heights_on_connected_tail F _ compact
  have hit:a∈(fun p:s.carrier=>F.homeo (s.position p) 2) '' U:=onto ▸ mem_univ _
  obtain ⟨q,qu,eq⟩:=hit
  exact disjoint_left.mp away qu eq

/-- For all but countably many heights there is an actual noncompact
connected component, even when finite compact components also occur. -/
theorem PaperSurface.generic_physical_plane_has_noncompact_component (s:PaperSurface) (F:HelicoidSpatialFrame) :
    ∃ B:Set ℝ, B.Countable ∧ ∀a∉B,
      ∃p:(fun q:s.carrier=>F.homeo (s.position q) 2) ⁻¹' {a}, ¬ IsCompact (connectedComponent p):=by
  classical
  obtain ⟨B,count,rep⟩:=s.generic_height_finitely_many_compact_components F
  refine ⟨B,count,?_⟩
  intro a out
  obtain ⟨Q,finiteRep⟩:=rep a out
  let S: Set s.carrier:=(fun q:s.carrier=>F.homeo (s.position q) 2) ⁻¹' {a}
  by_contra! all
  have cover:(univ:Set S)=⋃q∈Q,connectedComponent q:=by
    apply eq_comm.mp
    apply eq_univ_of_forall
    intro p
    obtain ⟨q,mem,eq⟩:=finiteRep p (all p)
    exact mem_iUnion.mpr ⟨q,mem_iUnion.mpr ⟨mem,eq ▸ mem_connectedComponent⟩⟩
  have cu:IsCompact (univ:Set S):=by rw [cover];exact Q.finite_toSet.isCompact_biUnion (fun q _=>all q)
  have ci:=cu.image (continuous_subtype_val (p:=fun q:s.carrier=>q∈S))
  apply s.height_fiber_not_compact F a
  rw [image_univ,Subtype.range_val] at ci
  exact ci

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.PaperSurface.all_heights_on_connected_tail
#print axioms TwoAxisHelicoid.Paper.PaperSurface.height_fiber_not_compact
#print axioms TwoAxisHelicoid.Paper.PaperSurface.generic_physical_plane_has_noncompact_component

