import TwoAxisHelicoid.PaperTheAxialHalfTurnPreservesMaterialHeightAndNegatesEveryTransverseCoordinate
import TwoAxisHelicoid.PaperTheSameOriginalAngularStripHasUniformlySublinearHeightOnItsEntireSector
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace Matrix
open scoped Topology RealInnerProductSpace unitInterval

/-- On the original material strip, comparing with the true half turn
round the concentration axis proves one strict height order even for
half-integral sheet shifts. -/
theorem the_actual_axial_half_turn_propagates_the_strict_height_order_throughout_every_angular_strip
    (s:PaperSurface)(N:s.carrier→E3)(nc:Continuous N)(unit:∀q,‖N q‖=1)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    {m:E3}(mu:‖m‖=1)(P:E3→L[ℝ]ℂ)(iso:∀v,‖fixedNormalProjection m v‖=‖P v‖)
    (ker:∀v:E3,P v=0 ↔ v∈range (fun t:ℝ=>t • m))(f:s.carrier≃ₜs.carrier)
    (ax:∀q,P (coordinateToEuclidean (s.position (f q)))= -P (coordinateToEuclidean (s.position q)) ∧
      inner ℝ m (coordinateToEuclidean (s.position (f q)))=inner ℝ m (coordinateToEuclidean (s.position q)))
    {B:ℝ}(G:C(unitInterval×Ici B,s.carrier)){θ:ℝ}
    (phase:∀t r,P (coordinateToEuclidean (s.position (G (t,r))))=(r:ℂ)*Complex.exp (((θ*(t:ℝ):ℝ):ℂ)*Complex.I))
    (reg:∀t r,inner ℝ m (N (G (t,r)))≠0)
    (d:ℝ)(dp:0<d)(du:d≤1)(antipodal:Complex.exp (((θ*d:ℝ):ℂ)*Complex.I)= -1)
    (seed:∀r:Ici B,inner ℝ m (coordinateToEuclidean (s.position (G (⟨d,dp.le,du⟩,r))))≠inner ℝ m (coordinateToEuclidean (s.position (G (0,r))))):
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
  let _:PreconnectedSpace T:=isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have ne(x:T×Ici B):F x≠0:=by
    intro e
    let r:=x.2
    let a:C(T,s.carrier):=⟨fun j=>G (hi j,r),G.continuous.comp (ch.prodMk continuous_const)⟩
    let b:C(T,s.carrier):=⟨fun j=>f (G (lo j,r)),f.continuous.comp (G.continuous.comp (cl.prodMk continuous_const))⟩
    have phaseEq(j:T):P (coordinateToEuclidean (s.position (a j)))=P (coordinateToEuclidean (s.position (b j))):=by
      change P (coordinateToEuclidean (s.position (G (hi j,r))))=P (coordinateToEuclidean (s.position (f (G (lo j,r)))))
      rw [(ax _).1,phase,phase]
      change (r:ℂ)*Complex.exp (((θ*((j:ℝ)+d):ℝ):ℂ)*Complex.I)= -((r:ℂ)*Complex.exp (((θ*(j:ℝ):ℝ):ℂ)*Complex.I))
      rw [mul_add,Complex.ofReal_add,add_mul,Complex.exp_add,antipodal]
      ring
    have equal0:a x.1=b x.1:=the_two_transverse_coordinates_and_true_height_separate_original_material_points s mu P ker (phaseEq _) ((sub_eq_zero.mp e).trans (ax _).2.symm)
    have projEq(j:T):fixedNormalProjection m (coordinateToEuclidean (s.position (a j)))=fixedNormalProjection m (coordinateToEuclidean (s.position (b j))):=by
      apply sub_eq_zero.mp
      rw [←map_sub,←norm_eq_zero,iso,map_sub,phaseEq,sub_self,norm_zero]
    let o:T:=⟨0,le_rfl,sub_nonneg.mpr du⟩
    have coll:=a_transverse_material_lift_of_the_physical_projection_is_unique s N nc unit orth mu a b (fun j=>reg (hi j) r) projEq x.1 equal0 o
    have left:lo o=0:=Subtype.ext rfl
    have right:hi o=⟨d,dp.le,du⟩:=Subtype.ext (zero_add d)
    change G (hi o,r)=f (G (lo o,r)) at coll
    rw [left,right] at coll
    exact seed r ((congrArg (fun q=>inner ℝ m (coordinateToEuclidean (s.position q))) coll).trans (ax _).2)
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
#print axioms TwoAxisHelicoid.Paper.the_actual_axial_half_turn_propagates_the_strict_height_order_throughout_every_angular_strip

