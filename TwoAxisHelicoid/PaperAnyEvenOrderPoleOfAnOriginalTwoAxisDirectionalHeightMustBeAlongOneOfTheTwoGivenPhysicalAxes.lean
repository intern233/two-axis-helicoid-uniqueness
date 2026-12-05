import TwoAxisHelicoid.PaperAnActualHarmonicHeightVanishingOnTwoOrthogonalDiametersCannotHaveEvenMeromorphicDifferentialOrder
import TwoAxisHelicoid.PaperEveryMeasuredDirectionalHeightDifferentialHasTheSameMeromorphicOrderInAnyTwoGenuinePunctureCoordinates
import TwoAxisHelicoid.PaperTheActualHorizontalAndVerticalLinesAreOrthogonalDiametersInOneHolomorphicEndChart
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function Complex Matrix
open scoped Topology ComplexConjugate Manifold ContDiff Matrix
/-- For the direction orthogonal to both given lines, each finite
meromorphic order of the actual Hodge differential at the puncture is
odd. This statement is invariant under the choice of genuine chart. -/
theorem the_common_perpendicular_of_two_original_axes_cannot_have_even_meromorphic_height_order
    {M:Set E3}(hm:IsEmbeddedMinimalPuncturedTorus M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S)(ax:x1Axis⊆M)(az:x3Axis⊆M):
    letI:=S
    ∀(E:PuncturedComplexEnd M),E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M →
    ∀a:E3,a 0=0 → a 2=0 → MeromorphicAt (paperChartDirectionalHeight N E.coord a) 0 →
    ∀k:ℤ,meromorphicOrderAt (paperChartDirectionalHeight N E.coord a) 0≠((2*k:ℤ):WithTop ℤ):=by
  let _:=S
  let _:=hS.1
  intro E he a a0 a2 ma k ord
  obtain ⟨D,ρ,hd,rp,_,diam⟩:=the_two_original_material_axes_are_exactly_the_two_orthogonal_diameters_near_the_genuine_puncture hm normal hS ax az
  obtain ⟨md,od⟩:=the_meromorphic_order_of_any_genuine_directional_height_is_invariant_under_change_of_puncture hm normal hS D E hd he a ma
  let h:=fun w=>WithLp.ofLp a ⬝ᵥ WithLp.ofLp (D.coord.symm w:E3)
  have dz:=the_actual_directional_hodge_height_reconstructs_the_physical_projection_derivative hm normal hS D hd a
  have target:∀ᶠ z in 𝓝[≠](0:ℂ),z∈D.coord.target:=by
    rw [D.target_eq];exact inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ D.radius_pos)) self_mem_nhdsWithin
  have vanish:∀ᶠ z in 𝓝[≠](0:ℂ),z.im=0 ∨ z.re=0 → h z=0:=by
    filter_upwards [target,nhdsWithin_le_nhds (ball_mem_nhds (0:ℂ) rp)] with z hz small
    have p:=diam (D.coord.symm z) (D.coord.map_target hz) (by simpa only [D.coord.right_inv hz] using mem_ball_zero_iff.mp small)
    rw [D.coord.right_inv hz] at p
    have y:(D.coord.symm z:E3) 1=0 → h z=0:=by
      intro y0
      change WithLp.ofLp a ⬝ᵥ WithLp.ofLp (D.coord.symm z:E3)=0
      rw [vec3_dotProduct]
      change a 0*(D.coord.symm z:E3) 0+a 1*(D.coord.symm z:E3) 1+a 2*(D.coord.symm z:E3) 2=0
      simp [a0,a2,y0]
    rintro (x|v)
    · obtain ⟨t,eq⟩:=p.1.mpr x
      exact y (congrArg (fun d:E3=>d 1) eq.symm)
    · obtain ⟨t,eq⟩:=p.2.mpr v
      exact y (congrArg (fun d:E3=>d 1) eq.symm)
  have xray:∀ᶠ t in 𝓝[≠](0:ℝ),h (t • (1:ℂ))=0:=
    ((a_nonzero_complex_ray_approaches_the_deleted_origin 1 one_ne_zero).eventually vanish).mono fun t ht=>ht (Or.inl (by simp))
  have zray:∀ᶠ t in 𝓝[≠](0:ℝ),h (t • I)=0:=
    ((a_nonzero_complex_ray_approaches_the_deleted_origin I I_ne_zero).eventually vanish).mono fun t ht=>ht (Or.inr (by simp))
  exact a_true_height_vanishing_on_two_orthogonal_diameters_excludes_every_even_meromorphic_order dz xray zray md k (od.trans ord)

/-- Any actual second-order height pole on a two-axis original picks one
of the two straight lines already present. More generally this holds
for every finite even order, with no end normal estimate assumed. -/
theorem every_even_meromorphic_order_of_a_genuine_two_axis_height_selects_one_of_the_two_original_lines
    {M:Set E3}(hm:IsEmbeddedMinimalPuncturedTorus M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S)(ax:x1Axis⊆M)(az:x3Axis⊆M):
    letI:=S
    ∀(E:PuncturedComplexEnd M),E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M →
    ∀a:E3,MeromorphicAt (paperChartDirectionalHeight N E.coord a) 0 →
    (∃k:ℤ,meromorphicOrderAt (paperChartDirectionalHeight N E.coord a) 0=((2*k:ℤ):WithTop ℤ)) →
    (a 1=0 ∧ a 2=0) ∨ (a 0=0 ∧ a 1=0):=by
  let _:=S
  let _:=hS.1
  intro E he a mer ⟨k,ord⟩
  rcases any_meromorphic_height_of_an_original_two_axis_surface_is_supported_on_a_single_coordinate hm normal hS ax az E he a mer with x|y|z
  · exact Or.inl x
  · exact (the_common_perpendicular_of_two_original_axes_cannot_have_even_meromorphic_height_order hm normal hS ax az E he a y.1 y.2 mer k ord).elim
  · exact Or.inr z
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_common_perpendicular_of_two_original_axes_cannot_have_even_meromorphic_height_order
#print axioms TwoAxisHelicoid.Paper.every_even_meromorphic_order_of_a_genuine_two_axis_height_selects_one_of_the_two_original_lines
