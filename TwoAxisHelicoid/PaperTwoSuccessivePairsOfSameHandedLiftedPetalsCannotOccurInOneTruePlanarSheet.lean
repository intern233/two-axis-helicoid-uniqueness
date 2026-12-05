import TwoAxisHelicoid.PaperTwoGenuinePlanarCyclesCannotHaveJustOneTopologicallyCrossingVertex
import Mathlib.Analysis.Complex.Convex
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric Complex
open scoped Topology
/-- Removing the initial endpoint of an embedded closed arc leaves a connected
set, including the terminal endpoint. -/
theorem the_material_part_of_an_actual_arc_after_its_start_is_preconnected
    {J:Set Schoenflies.Plane}{v w:Schoenflies.Plane}
    (arc:Schoenflies.IsArcBetween J v w): IsPreconnected (J \ {v}) :=by
  obtain ⟨f,cf,inj,im,f0,_⟩:=arc
  have same:f '' Ioc 0 1=J \ {v}:=by
    ext q
    constructor
    · rintro ⟨t,ht,rfl⟩
      refine ⟨im ▸ mem_image_of_mem f ⟨ht.1.le,ht.2⟩,?_⟩
      intro eq
      exact ht.1.ne' (inj ⟨ht.1.le,ht.2⟩ Schoenflies.zero_mem_I ((show f t=v from eq).trans f0.symm))
    · rintro ⟨includedPoint,ne⟩
      rw [←im] at includedPoint
      obtain ⟨t,ht,rfl⟩:=includedPoint
      exact ⟨t,⟨lt_of_le_of_ne ht.1 (fun eq=>ne (by change f t=v;rw [←eq];exact f0)),ht.2⟩,rfl⟩
  rw [←same]
  exact isPreconnected_Ioc.image f (cf.mono (fun _ u=>⟨u.1.le,u.2⟩))

/-- The two edges from one lifted vertex to the next make a Jordan curve.
The next pair cannot return to one common vertex with their outgoing edges
on opposite sides of that curve. The local chart is the actual projection
chart at the shared vertex. -/
theorem no_two_consecutive_same_handed_material_petals_in_a_planar_end
    {A B C D:Set Schoenflies.Plane}{u v w:Schoenflies.Plane}
    (first:Schoenflies.IsArcBetween A u v)(second:Schoenflies.IsArcBetween B u v)
    (meet:∀q∈A,q∈B→q=u∨q=v)
    (third:Schoenflies.IsArcBetween C v w)(fourth:Schoenflies.IsArcBetween D v w)
    (different:w≠v)(noncross:(C∪D)\{v}⊆(A∪B)ᶜ)
    (e:OpenPartialHomeomorph Schoenflies.Plane ℂ)(ve:v∈e.source)
    {r:ℝ}(rp:0<r)(chart:ball (e v) r⊆e.target)
    (straight:∀t∈ball (e v) r,e.symm t∈A∪B ↔ t.im=(e v).im)
    (up:∃t∈ball (e v) r,(e v).im<t.im ∧ e.symm t∈C∪D)
    (down:∃t∈ball (e v) r,t.im<(e v).im ∧ e.symm t∈C∪D):False:=by
  let H:=A∪B
  let K:=(C∪D)\{v}
  let G:=ball (e v) r
  let P:=G∩{t:ℂ|(e v).im<t.im}
  let Q:=G∩{t:ℂ|t.im<(e v).im}
  have wC:w∈C\{v}:=⟨third.right_mem,different⟩
  have wD:w∈D\{v}:=⟨fourth.right_mem,different⟩
  have conn:IsPreconnected K:=by
    change IsPreconnected ((C∪D)\{v})
    rw [Set.union_sdiff_distrib]
    exact (the_material_part_of_an_actual_arc_after_its_start_is_preconnected third).union w wC wD
      (the_material_part_of_an_actual_arc_after_its_start_is_preconnected fourth)
  have upper:Convex ℝ P:=(convex_ball _ _).inter (convex_halfSpace_gt Complex.imCLM.toLinearMap.isLinear _)
  have lower:Convex ℝ Q:=(convex_ball _ _).inter (convex_halfSpace_lt Complex.imCLM.toLinearMap.isLinear _)
  have ps:P⊆e.target:=fun _ t=>chart t.1
  have qs:Q⊆e.target:=fun _ t=>chart t.1
  let U:=e.source∩e ⁻¹' G
  apply one_connected_avoiding_track_cannot_meet_both_local_sides_of_a_planar_material_cycle
    (C:=H) (A:=e.symm '' P) (B:=e.symm '' Q) (D:=K) (U:=U) (v:=v)
    (Schoenflies.IsJordanCurve.of_two_arcs first second.reverse meet) (Or.inl first.right_mem)
    (Filter.inter_mem (e.open_source.mem_nhds ve) ((e.continuousAt ve).eventually (ball_mem_nhds _ rp)))
  · rintro q ⟨⟨qe,qg⟩,off⟩
    have ne:(e q).im≠(e v).im:=fun same=>off ((e.left_inv qe) ▸ ((straight (e q) qg).2 same))
    rcases lt_or_gt_of_ne ne with neg|pos
    · exact Or.inr ⟨e q,⟨qg,neg⟩,e.left_inv qe⟩
    · exact Or.inl ⟨e q,⟨qg,pos⟩,e.left_inv qe⟩
  · exact upper.isPreconnected.image _ (e.continuousOn_symm.mono ps)
  · exact lower.isPreconnected.image _ (e.continuousOn_symm.mono qs)
  · exact conn
  · rintro q ⟨t,ht,rfl⟩ hit
    exact ht.2.ne' ((straight t ht.1).1 hit)
  · rintro q ⟨t,ht,rfl⟩ hit
    exact ht.2.ne ((straight t ht.1).1 hit)
  · exact noncross
  · obtain ⟨t,tg,tp,tc⟩:=up
    refine ⟨e.symm t,⟨t,⟨tg,tp⟩,rfl⟩,tc,?_⟩
    intro eq
    have h:e v=t:=(congrArg e (show e.symm t=v from eq)).symm.trans (e.right_inv (chart tg))
    exact tp.ne (congrArg Complex.im h)
  · obtain ⟨t,tg,tp,tc⟩:=down
    refine ⟨e.symm t,⟨t,⟨tg,tp⟩,rfl⟩,tc,?_⟩
    intro eq
    have h:e v=t:=(congrArg e (show e.symm t=v from eq)).symm.trans (e.right_inv (chart tg))
    exact tp.ne' (congrArg Complex.im h)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.no_two_consecutive_same_handed_material_petals_in_a_planar_end
