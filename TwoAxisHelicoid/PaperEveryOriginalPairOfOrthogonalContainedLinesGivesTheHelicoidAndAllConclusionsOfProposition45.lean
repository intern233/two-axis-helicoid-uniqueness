import TwoAxisHelicoid.PaperTheOriginalTwoAxisUniquenessTheoremFromTheRegularTangentPetalObstruction
import TwoAxisHelicoid.PaperProposition45
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Filter Metric Topology InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace unitInterval

/-- Existence of the helicoid in the original affine frame follows from
the two straight lines and the proper embedded punctured-torus surface. -/
theorem two_lines_asymptotic_helicoid : TwoLinesAsymptoticHelicoid := by
  intro M raw lines
  obtain ⟨s,rfl⟩ := raw
  obtain ⟨F,ax,az,_⟩ := the_original_orthogonal_lines_hypothesis_supplies_a_framed_holomorphic_puncture_and_actual_rhombic_marking s lines
  let t := s.transport F
  have hx (u : ℝ) : (![u,0,0] : Fin 3 → ℝ) ∈ range t.position := by
    obtain ⟨p,hp⟩ := ax ⟨u,rfl⟩
    exact ⟨p,congrArg WithLp.ofLp hp⟩
  have hz (u : ℝ) : (![0,0,u] : Fin 3 → ℝ) ∈ range t.position := by
    obtain ⟨p,hp⟩ := az ⟨u,rfl⟩
    exact ⟨p,congrArg WithLp.ofLp hp⟩
  obtain ⟨N,normal⟩ := raw_punctured_torus_has_geometric_unit_normal (show IsEmbeddedMinimalPuncturedTorus t.image from ⟨t,rfl⟩)
  rcases two_actual_axes_force_an_asymptotic_helicoid_or_the_persistent_perpendicular_direction t hx hz normal with near | ⟨lim,_⟩
  · exact a_true_helicoidal_distance_asymptote_descends_through_any_rigid_frame s F near
  · obtain ⟨a,l,S,L,A,finer,sh,_,blow,reg,hits,out,fp,central,gap,z,sz,unit⟩ :=
      the_remaining_perpendicular_direction_supplies_a_unit_isolated_singularity_of_a_genuine_central_plane t hx hz normal lim
    have zero := a_genuine_perpendicular_central_plane_with_relatively_separated_coplanar_singularities_has_no_nonzero_singularity
      t hx hz A finer sh blow reg hits out fp central gap z sz
    rw [zero,norm_zero] at unit
    exact False.elim (zero_ne_one unit)

/-- Proposition 4.5 with the asymptote constructed from the actual two-line
surface. Its graph, axis and ruling assertions also hold for every specified
helicoid satisfying the positional asymptote condition of the paper. -/
theorem paper_proposition_4_5_unconditional {M ℓ₁ ℓ₂ : Set E3} {v₁ v₂ : E3}
    (surface : IsEmbeddedMinimalPuncturedTorus M)
    (h₁ : IsLineWithDirection ℓ₁ v₁) (h₂ : IsLineWithDirection ℓ₂ v₂)
    (orth : inner ℝ v₁ v₂ = 0) (sub₁ : ℓ₁ ⊆ M) (sub₂ : ℓ₂ ⊆ M) :
    (∃ H, IsHelicoid H ∧ DistTendsToZero M H) ∧
      (∀ H, IsHelicoid H → DistTendsToZero M H → HasC1GraphEnd M H ∧
        ((IsHelicoidWithAxis H ℓ₁ ∧ IsHelicoidRuling H ℓ₂) ∨
         (IsHelicoidWithAxis H ℓ₂ ∧ IsHelicoidRuling H ℓ₁))) ∧ InClassC M := by
  obtain ⟨H,hh,near⟩ := two_lines_asymptotic_helicoid M surface ⟨ℓ₁,ℓ₂,v₁,v₂,h₁,h₂,orth,sub₁,sub₂⟩
  have full (J : Set E3) := paper_proposition_4_5 (H:=J) surface h₁ h₂ orth sub₁ sub₂
  refine ⟨⟨H,hh,near⟩,fun K hk close => ⟨(full K hk close).1,(full K hk close).2.1⟩,(full H hh near).2.2⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.two_lines_asymptotic_helicoid
#print axioms TwoAxisHelicoid.Paper.paper_proposition_4_5_unconditional
