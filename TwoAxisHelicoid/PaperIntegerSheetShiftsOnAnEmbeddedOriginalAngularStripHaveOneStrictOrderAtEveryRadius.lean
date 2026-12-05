import TwoAxisHelicoid.PaperAllHighRadiusMaterialLiftsOfAngularStripsAreInjectiveThroughoutEveryFiniteNumberOfTurns
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Metric Filter Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace unitInterval

/-- If both transverse coordinates and the true height agree, the material
points agree by the original spatial embedding. -/
theorem the_two_transverse_coordinates_and_true_height_separate_original_material_points
    (s:PaperSurface){m:E3}(mu:‖m‖=1)(P:E3→L[ℝ]ℂ)(ker:∀v:E3,P v=0 ↔ v∈range (fun t:ℝ=>t • m))
    {p q:s.carrier}(same:P (coordinateToEuclidean (s.position p))=P (coordinateToEuclidean (s.position q)))
    (h:inner ℝ m (coordinateToEuclidean (s.position p))=inner ℝ m (coordinateToEuclidean (s.position q))):p=q:=by
  let X:=coordinateToEuclidean ∘ s.position
  obtain ⟨t,eq⟩:=(ker (X p-X q)).mp (by rw [map_sub,sub_eq_zero];exact same)
  have ht:=congrArg (fun y:E3=>inner ℝ m y) eq
  simp only [real_inner_smul_right,real_inner_self_eq_norm_sq,mu,one_pow,mul_one,inner_sub_right] at ht
  have z:t=0:=ht.trans (sub_eq_zero.mpr h)
  have eqx:X p=X q:=sub_eq_zero.mp (by rw [←eq,z];exact zero_smul ℝ m)
  exact (surfaceCartesianEquiv.symm.toHomeomorph.isEmbedding.comp s.closedEmbedding.isEmbedding).injective eqx

/-- Consecutive turns in the true angular strip maintain one strict height
order throughout every initial angle and every exterior radius. The order
may be chosen by comparing any one pair of actual material points. -/
theorem original_injective_angular_strips_order_every_pair_of_integer_sheet_translates_consistently
    (s:PaperSurface){m:E3}(mu:‖m‖=1)(P:E3→L[ℝ]ℂ)(ker:∀v:E3,P v=0 ↔ v∈range (fun t:ℝ=>t • m))
    {B:ℝ}(G:C(unitInterval×Ici B,s.carrier))(inj:Injective G)
    (d:ℝ)(dp:0<d)(_du:d≤1)
    (period:∀t u:unitInterval,(u:ℝ)=(t:ℝ)+d→∀r:Ici B,
      P (coordinateToEuclidean (s.position (G (t,r))))=P (coordinateToEuclidean (s.position (G (u,r))))):
    let H:=fun (t:unitInterval)(r:Ici B)=>inner ℝ m (coordinateToEuclidean (s.position (G (t,r))))
    (∀t u:unitInterval,(u:ℝ)=(t:ℝ)+d→∀r:Ici B,H t r<H u r) ∨
    (∀t u:unitInterval,(u:ℝ)=(t:ℝ)+d→∀r:Ici B,H u r<H t r):=by
  intro H
  let T:=Icc (0:ℝ) (1-d)
  let lo:T→unitInterval:=fun x=>⟨x.1,x.2.1,by linarith [x.2.2]⟩
  let hi:T→unitInterval:=fun x=>⟨x.1+d,by linarith [x.2.1],by linarith [x.2.2]⟩
  have cl:Continuous lo:=continuous_subtype_val.subtype_mk _
  have ch:Continuous hi:=(continuous_subtype_val.add continuous_const).subtype_mk _
  let F:=fun x:T×Ici B=>H (hi x.1) x.2-H (lo x.1) x.2
  have cH:Continuous (fun x:unitInterval×Ici B=>H x.1 x.2):=(innerSL ℝ m).continuous.comp (coordinateToEuclidean.continuous.comp
    (s.closedEmbedding.continuous.comp G.continuous))
  have c:Continuous F:=(cH.comp ((ch.comp continuous_fst).prodMk continuous_snd)).sub (cH.comp ((cl.comp continuous_fst).prodMk continuous_snd))
  have ne(x:T×Ici B):F x≠0:=by
    intro e
    have same:=the_two_transverse_coordinates_and_true_height_separate_original_material_points s mu P ker
      (period (lo x.1) (hi x.1) rfl x.2) (sub_eq_zero.mp e).symm
    have a:=congrArg (fun z:unitInterval×Ici B=>(z.1:ℝ)) (inj same)
    change (x.1:ℝ)=(x.1:ℝ)+d at a
    linarith only [a,dp]
  let _:PreconnectedSpace T:=isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  let _:PreconnectedSpace (Ici B):=isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ici
  have sign:= (isPreconnected_range c).subset_or_subset (isOpen_Iio (a:=(0:ℝ))) isOpen_Ioi
    (disjoint_left.mpr (fun x (a:x<0) (b:0<x)=>a.not_ge b.le)) (show range F⊆Iio 0∪Ioi 0 by rintro _ ⟨x,rfl⟩;exact lt_or_gt_of_ne (ne x))
  have conv(t u:unitInterval)(e:(u:ℝ)=(t:ℝ)+d):
      ∃x:T,lo x=t ∧ hi x=u:=by
    let x:T:=⟨t,t.2.1,by linarith [u.2.2]⟩
    exact ⟨x,Subtype.ext rfl,Subtype.ext e.symm⟩
  rcases sign with neg|pos
  · right
    intro t u eq r
    obtain ⟨x,rfl,rfl⟩:=conv t u eq
    exact sub_neg.mp (neg (mem_range_self (x,r)))
  · left
    intro t u eq r
    obtain ⟨x,rfl,rfl⟩:=conv t u eq
    exact sub_pos.mp (pos (mem_range_self (x,r)))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_two_transverse_coordinates_and_true_height_separate_original_material_points
#print axioms TwoAxisHelicoid.Paper.original_injective_angular_strips_order_every_pair_of_integer_sheet_translates_consistently
