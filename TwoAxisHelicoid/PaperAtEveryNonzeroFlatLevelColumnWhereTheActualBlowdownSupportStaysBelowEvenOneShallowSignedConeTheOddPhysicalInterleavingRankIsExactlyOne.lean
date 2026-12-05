import TwoAxisHelicoid.PaperEveryNonSimpleOriginalSpiralColumnHasUniversalTwoSidedLinearHeightExcursionsInItsOwnActualBlowdownSupportOnEveryPrescribedSmallConcentricSphericalShell
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace
open scoped Topology RealInnerProductSpace
theorem a_local_single_sided_shallow_cone_bound_for_the_actual_blowdown_support_at_one_true_nonzero_column_forces_exactly_one_interleaving_sheet_and_physical_displacement_two_on_its_whole_punctured_annulus
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    {a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(shr:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (sing:∀z∈S,∀V∈𝓝 z,∀K:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      K<surfaceCurvatureScale (fun w=>a i • s.position w) p)
    (regular:∀z∉S,∃V∈𝓝 z,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun w=>a i • s.position w) p≤B)
    (hits:∀z∈L,∀V∈𝓝 z,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (miss:∀z∉L,∃V∈𝓝 z,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {z m:E3}{c:ℝ}(nz:z≠0)(zs:z∈S)(level:inner ℝ z m=c)(flat:IsFlatBlowdownPlane A m c)
    {σ h:ℝ}(sign:σ=1 ∨ σ= -1)(hp:0<h)
    (cone:∀x∈L,dist x z<h → σ*(inner ℝ x m-c)≤(otherHalfLemmaBHMax 1/16)*dist x z):
    ∃d>0,∃e:ℝ,(e=1 ∨ e= -1) ∧ ∀r∈Ioc (0:ℝ) d,
      HasBasedMaterialMonodromyAtRealRay s N a l z flat.1 r e 1 ∧
      ∀e':ℝ,∀j':ℕ,(e'=1 ∨ e'= -1) → HasBasedMaterialMonodromyAtRealRay s N a l z flat.1 r e' j' → e'=e ∧ j'=1:=by
  obtain ⟨d,e,j,dp,sg,_,own,alt⟩:=every_non_simple_genuine_spiral_column_has_a_universally_proportional_two_sided_transverse_excursion_in_its_own_blowdown_support_at_every_small_prescribed_concentric_spherical_shell s normal finer shr A sing regular hits miss nz zs level flat
  have simple:j=1:=by
    rcases alt with ok|wide
    · exact ok
    let r:=min d (h/4)
    have rp:0<r:=lt_min dp (by positivity)
    have rh:r≤h/4:=min_le_right _ _
    obtain ⟨x,hit,rd,lift⟩:=wide r ⟨rp,min_le_left _ _⟩ σ sign
    have tr:=cone x hit (by linarith only [rd.2,rh,hp])
    have bp:=otherHalfLemmaBHMax_pos (by norm_num:0<(1:ℝ))
    have lim:=mul_le_mul_of_nonneg_left rd.2 (by positivity:0≤otherHalfLemmaBHMax 1/16)
    exfalso
    nlinarith only [lift,tr,lim,mul_pos bp rp]
  subst j
  let R:=min d (‖z‖/2)
  have rp:0<R:=lt_min dp (half_pos (norm_pos_iff.mpr nz))
  refine ⟨R,rp,e,sg,?_⟩
  intro r hr
  have small:r<‖z‖:=hr.2.trans_lt ((min_le_right d (‖z‖/2)).trans_lt (half_lt_self (norm_pos_iff.mpr nz)))
  have one:=own r ⟨hr.1,hr.2.trans (min_le_left _ _)⟩
  refine ⟨one,?_⟩
  intro e' j' sg' owner
  exact any_two_based_low_seed_monodromy_data_on_circles_about_one_genuine_nonzero_flat_level_singularity_inside_its_regular_punctured_annulus_have_equal_orientation_and_equal_entire_rank s normal finer shr A sing regular hits miss nz zs level flat hr.1 le_rfl small sg' sg owner one
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_local_single_sided_shallow_cone_bound_for_the_actual_blowdown_support_at_one_true_nonzero_column_forces_exactly_one_interleaving_sheet_and_physical_displacement_two_on_its_whole_punctured_annulus
