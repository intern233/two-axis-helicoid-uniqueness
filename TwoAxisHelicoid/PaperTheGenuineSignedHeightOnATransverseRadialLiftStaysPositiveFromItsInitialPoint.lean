import TwoAxisHelicoid.PaperARadialMaterialLiftOverATrueTransverseAxisCannotChangeItsHeightSign
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace
/-- A positive initial height in either signed coordinate fixes its sign on
the whole true transverse radial lift, including every exterior radius. -/
theorem a_positive_initial_signed_height_persists_on_the_entire_projected_transverse_axis_ray
    (s:PaperSurface)(N:s.carrier→E3)(nc:Continuous N)(unit:∀q,‖N q‖=1)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    {m u:E3}(mu:‖m‖=1)(um:inner ℝ m u=0)(line:∀r:ℝ,r • u∈s.image)
    {B:ℝ}(g:C(Ici B,s.carrier))(reg:∀r,inner ℝ m (N (g r))≠0)
    (proj:∀r:Ici B,fixedNormalProjection m (coordinateToEuclidean (s.position (g r)))=(r:ℝ) • u)
    (h:E3→L[ℝ]ℝ)(same:∀v,|h v|=|inner ℝ m v|):
    let X:=coordinateToEuclidean ∘ s.position
    0<h (X (g ⟨B,show B≤B from le_rfl⟩))→∀r:Ici B,0<h (X (g r)):=by
  intro X pos
  let root:Ici B:=⟨B,show B≤B from le_rfl⟩
  let H:=fun r:Ici B=>h (X (g r))
  have atRoot:0<H root:=pos
  have sign:=every_transverse_radial_material_lift_over_a_true_straight_ray_has_one_height_sign s N nc unit orth mu um line g reg proj
  have nz(r:Ici B):H r≠0:=by
    intro zero
    have innerZero:inner ℝ m (X (g r))=0:=by
      apply abs_eq_zero.mp
      rw [←same, show h (X (g r))=0 from zero,abs_zero]
    rcases sign with onLine|up|down
    · have absRoot:=same (X (g root))
      rw [show X (g root)=(root:ℝ) • u from onLine root,real_inner_smul_right,um,mul_zero,abs_zero] at absRoot
      exact atRoot.ne' (abs_eq_zero.mp (by change |h (X (g root))|=0;rw [show X (g root)=(root:ℝ) • u from onLine root];exact absRoot))
    · exact (up r).ne' innerZero
    · exact (down r).ne innerZero
  have cont:Continuous H:=h.continuous.comp (coordinateToEuclidean.continuous.comp (s.closedEmbedding.continuous.comp g.continuous))
  let _:PreconnectedSpace (Ici B):=isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ici
  have cov:range H⊆Iio 0∪Ioi 0:=by rintro _ ⟨r,rfl⟩;exact lt_or_gt_of_ne (nz r)
  rcases (isPreconnected_range cont).subset_or_subset isOpen_Iio isOpen_Ioi
    (disjoint_left.mpr (fun x (a:x<0) (b:0<x)=>a.not_ge b.le)) cov with lo|hi
  · exact False.elim (atRoot.not_gt (lo (mem_range_self root)))
  · exact fun r=>hi (mem_range_self r)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_positive_initial_signed_height_persists_on_the_entire_projected_transverse_axis_ray
