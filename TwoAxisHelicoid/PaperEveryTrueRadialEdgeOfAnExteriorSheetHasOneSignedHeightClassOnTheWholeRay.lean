import TwoAxisHelicoid.PaperTheGenuineSignedHeightOnATransverseRadialLiftStaysPositiveFromItsInitialPoint
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace
/-- No angular edge contributes more than one boundary sign class. This
holds for both orientations of the genuine spatial height and covers the
case in which the edge is the actual straight line. -/
theorem either_every_point_on_the_genuine_projected_radial_edge_has_positive_signed_height_or_every_height_is_nonpositive
    (s:PaperSurface)(N:s.carrier→E3)(nc:Continuous N)(unit:∀q,‖N q‖=1)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    {m u:E3}(mu:‖m‖=1)(um:inner ℝ m u=0)(line:∀r:ℝ,r • u∈s.image)
    {B:ℝ}(g:C(Ici B,s.carrier))(reg:∀r,inner ℝ m (N (g r))≠0)
    (proj:∀r:Ici B,fixedNormalProjection m (coordinateToEuclidean (s.position (g r)))=(r:ℝ) • u)
    (h:E3→L[ℝ]ℝ)(same:∀v,|h v|=|inner ℝ m v|):
    let X:=coordinateToEuclidean ∘ s.position
    (∀r:Ici B,0<h (X (g r))) ∨ (∀r:Ici B,h (X (g r))≤0):=by
  intro X
  let o:Ici B:=⟨B,show B≤B from le_rfl⟩
  rcases lt_trichotomy (h (X (g o))) 0 with neg|zero|pos
  · have absNeg(v:E3):|(-h) v|=|inner ℝ m v|:=by change |-(h v)|=_;rw [abs_neg,same]
    have all:=a_positive_initial_signed_height_persists_on_the_entire_projected_transverse_axis_ray
      s N nc unit orth mu um line g reg proj (-h) absNeg (neg_pos.mpr neg)
    exact Or.inr (fun r=>(neg_pos.mp (all r)).le)
  · have raw:inner ℝ m (X (g o))=0:=abs_eq_zero.mp (by rw [←same,zero,abs_zero])
    rcases every_transverse_radial_material_lift_over_a_true_straight_ray_has_one_height_sign s N nc unit orth mu um line g reg proj with straight|up|down
    · refine Or.inr (fun r=>(abs_eq_zero.mp ?_).le)
      rw [same,show X (g r)=(r:ℝ) • u from straight r,real_inner_smul_right,um,mul_zero,abs_zero]
    · exact False.elim ((up o).ne' raw)
    · exact False.elim ((down o).ne raw)
  · exact Or.inl (a_positive_initial_signed_height_persists_on_the_entire_projected_transverse_axis_ray
      s N nc unit orth mu um line g reg proj h same pos)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.either_every_point_on_the_genuine_projected_radial_edge_has_positive_signed_height_or_every_height_is_nonpositive
