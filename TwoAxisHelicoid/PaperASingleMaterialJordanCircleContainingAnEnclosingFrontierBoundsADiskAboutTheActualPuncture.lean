import TwoAxisHelicoid.PaperEveryHighProperPunctureLevelCarriesASmallConnectedEnclosingContinuumOnItsExactLevel
import TwoAxisHelicoid.PrescribedPlanarSchoenflies
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology

private theorem a_connected_set_avoiding_an_open_frontier_stays_inside_if_it_meets_the_open_set
    {O A:Set ℂ}(op:IsOpen O)(conn:IsPreconnected A)(meet:(A∩O).Nonempty)(miss:Disjoint A (frontier O)):
    A⊆O:=by
  apply conn.subset_left_of_subset_union op isClosed_closure.isOpen_compl (Set.disjoint_left.mpr fun x ox outside=>outside (subset_closure ox)) _ meet
  intro x ax
  by_cases ox:x∈O
  · exact Or.inl ox
  · exact Or.inr (fun cl=>Set.disjoint_left.mp miss ax ⟨cl,fun h=>ox (interior_subset h)⟩)

/-- If a single Jordan circle in the punctured coordinate contains the
frontier of a bounded neighborhood of the puncture, its prescribed
parametrization extends across a disk containing zero. Its whole closed
disk lies in the closure of that same neighborhood. -/
theorem a_single_puncture_avoiding_jordan_curve_containing_an_enclosing_frontier_encloses_zero_with_its_prescribed_parameter
    (γ:sphere (0:ℂ) 1→ℂ)(emb:IsEmbedding γ)(avoids:∀z,γ z≠0)
    {D:Set ℂ}(op:IsOpen D)(origin:(0:ℂ)∈D)(bd:Bornology.IsBounded D)
    (edge:frontier D⊆range γ):
    ∃F:ℂ≃ₜℂ,(∀z:sphere (0:ℂ) 1,F (z:ℂ)=γ z) ∧ 0∈F '' ball (0:ℂ) 1 ∧
      F '' closedBall (0:ℂ) 1⊆closure D:=by
  obtain ⟨F,agree⟩:=planar_schoenflies_between_parametrizations Subtype.val γ IsEmbedding.subtypeVal emb
  let W:=F '' {z:ℂ|1<‖z‖}
  let V:=F '' ball (0:ℂ) 1
  have noW:Disjoint W (frontier D):=by
    apply Set.disjoint_left.mpr
    rintro z ⟨u,hu,rfl⟩ fz
    obtain ⟨t,eq⟩:=edge fz
    have h:(t:ℂ)=u:=F.injective (by rw [agree t,eq])
    exact (show 1<‖u‖ from hu).ne (h ▸ (mem_sphere_zero_iff_norm.mp t.property).symm)
  have unbounded:¬Bornology.IsBounded W:=by
    intro hb
    have setEq:Wᶜ=F '' closedBall (0:ℂ) 1:=by
      ext x
      obtain ⟨z,rfl⟩:=F.surjective x
      simp only [W,F.injective.mem_set_image,mem_compl_iff,mem_ofPred_eq,not_lt,mem_closedBall_zero_iff]
    have other:Bornology.IsBounded Wᶜ:=setEq ▸ ((isCompact_closedBall _ _).image F.continuous).isBounded
    have all:Bornology.IsBounded (univ:Set ℂ):=compl_union_self W ▸ other.union hb
    obtain ⟨b,bound⟩:=all.exists_norm_le
    have bad:=bound ((|b|+1:ℝ):ℂ) (mem_univ _)
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)] at bad
    linarith [le_abs_self b]
  have dis:Disjoint W D:=by
    rw [Set.disjoint_iff_inter_eq_empty]
    by_contra hit
    have meet: (W∩D).Nonempty:=Set.nonempty_iff_ne_empty.mpr hit
    have stay:=a_connected_set_avoiding_an_open_frontier_stays_inside_if_it_meets_the_open_set op
      ((complex_norm_exterior_isPreconnected (by norm_num:(0:ℝ)≤1)).image F F.continuous.continuousOn) meet noW
    exact unbounded (bd.subset stay)
  have zv:(0:ℂ)∈V:=by
    let z:=F.symm 0
    have eq:F z=0:=F.apply_symm_apply _
    refine ⟨z,mem_ball_zero_iff.mpr (lt_of_not_ge ?_),eq⟩
    intro ge
    rcases lt_or_eq_of_le ge with hi|rim
    · exact Set.disjoint_left.mp dis ⟨z,hi,eq⟩ origin
    · let t:sphere (0:ℂ) 1:=⟨z,mem_sphere_zero_iff_norm.mpr rim.symm⟩
      exact avoids t ((agree t).symm.trans eq)
  have noV:Disjoint V (frontier D):=by
    apply Set.disjoint_left.mpr
    rintro z ⟨u,hu,rfl⟩ fz
    obtain ⟨t,eq⟩:=edge fz
    have h:(t:ℂ)=u:=F.injective (by rw [agree t,eq])
    exact (mem_ball_zero_iff.mp hu).ne (h ▸ mem_sphere_zero_iff_norm.mp t.property)
  have stay:V⊆D:=a_connected_set_avoiding_an_open_frontier_stays_inside_if_it_meets_the_open_set op
    (isPreconnected_ball.image F F.continuous.continuousOn) ⟨0,zv,origin⟩ noV
  refine ⟨F,agree,zv,?_⟩
  have cl:closure V=F '' closedBall (0:ℂ) 1:=by rw [show V=F '' ball (0:ℂ) 1 from rfl,←F.image_closure,closure_ball _ one_ne_zero]
  exact cl ▸ closure_mono stay
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_single_puncture_avoiding_jordan_curve_containing_an_enclosing_frontier_encloses_zero_with_its_prescribed_parameter
