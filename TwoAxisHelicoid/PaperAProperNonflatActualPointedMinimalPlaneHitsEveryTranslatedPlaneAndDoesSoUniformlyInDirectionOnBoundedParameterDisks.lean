import TwoAxisHelicoid.PaperAnyLowerBoundForAnAffineHeightOfTheProperPointedGeodesicPlaneForcesThatHeightToBeConstant
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Metric Filter Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff
/-- Every direction on the same pointed limit realizes every real height. In every
direction both signed excursions past a specified height are already attained inside
one bounded geodesic parameter disk chosen uniformly over the unit sphere. -/
theorem CenteredOriginalPlaneCharts.surjective_heights_and_uniform_directional_excursions
    {s:PaperSurface}{q:ℕ→s.carrier}{b:ℕ→ℝ}{l:Ultrafilter ℕ}{F:ℂ→E3}
    (A:CenteredOriginalPlaneCharts s q b l F)(proper:IsProperMap F)(base:F 0=0)
    (side:∀n:E3,‖n‖=1→∀r>0,∃u:ℂ,‖F u‖<r ∧ 0<⟪F u,n⟫):
    (∀n:E3,‖n‖=1→Surjective (fun u=>⟪F u,n⟫)) ∧
    ∀H:ℝ,∃K>0,∀n:E3,‖n‖=1→∃u v:ℂ,‖u‖<K ∧ ‖v‖<K ∧ ⟪F u,n⟫ < -H ∧ H < ⟪F v,n⟫:=by
  classical
  have below(n:E3)(un:‖n‖=1)(h:ℝ):∃u:ℂ,⟪F u,n⟫<h:=by
    by_contra! low
    obtain ⟨v,_,pos⟩:=side n un 1 zero_lt_one
    have eq:=A.lower_bounded_affine_height_is_constant proper n un h low v
    simp [base] at eq
    exact (ne_of_gt pos) eq
  have above(n:E3)(un:‖n‖=1)(h:ℝ):∃u:ℂ,h<⟪F u,n⟫:=by
    obtain ⟨v,lt⟩:=below (-n) (by rwa [norm_neg]) (-h)
    exact ⟨v,by simpa only [inner_neg_right,neg_lt_neg_iff] using lt⟩
  constructor
  · intro n un h
    obtain ⟨u,hu⟩:=below n un h
    obtain ⟨v,hv⟩:=above n un h
    exact intermediate_value_univ u v (proper.continuous.inner continuous_const) ⟨hu.le,hv.le⟩
  intro H
  let S:=sphere (0:E3) 1
  choose v hits using fun n:S=>above n (mem_sphere_zero_iff_norm.mp n.property) H
  let U:=fun n:S=>{m:E3|H<⟪F (v n),m⟫}
  have op(n:S):IsOpen (U n):=isOpen_lt continuous_const (continuous_const.inner continuous_id)
  have sub:S⊆⋃n:S,U n:=by intro n hn;exact mem_iUnion.mpr ⟨⟨n,hn⟩,hits _⟩
  obtain ⟨P,cover⟩:=(isCompact_sphere (0:E3) 1).elim_finite_subcover U op sub
  obtain ⟨B,bound⟩:=((P.finite_toSet.image v).isBounded).exists_norm_le
  let K:=max B 0+1
  have high(n:E3)(un:‖n‖=1):∃z:ℂ,‖z‖<K ∧ H<⟪F z,n⟫:=by
    obtain ⟨i,ip,gt⟩:=mem_iUnion₂.mp (cover (mem_sphere_zero_iff_norm.mpr un))
    exact ⟨v i,(bound _ (mem_image_of_mem v ip)).trans_lt (lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)),gt⟩
  refine ⟨K,by dsimp [K];positivity,?_⟩
  intro n un
  obtain ⟨v,vk,hv⟩:=high n un
  obtain ⟨u,uk,hu⟩:=high (-n) (by rwa [norm_neg])
  refine ⟨u,v,uk,vk,?_,hv⟩
  simpa only [inner_neg_right,lt_neg] using hu
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.CenteredOriginalPlaneCharts.surjective_heights_and_uniform_directional_excursions
