import TwoAxisHelicoid.PaperEveryContinuousMaterialSectionOfAPlanarProjectionOnAnOpenDomainIsAnOpenEmbeddingAndItsEntireImageIsATrueLocalHomeomorphismRegionForTheProjection
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Metric Topology
open scoped Topology
/-- A genuine material disk with an escaping rim traps an entire connected
material component of the given observation window. -/
theorem a_material_component_in_a_prescribed_window_cannot_exit_an_injected_parameter_disk_whose_rim_misses_the_window
    {M:Type*}[TopologicalSpace M][ChartedSpace ℂ M][T2Space M]
    (f:ℂ→M){d:ℝ}(dp:0<d)(cont:ContinuousOn f (closedBall (0:ℂ) d))
    (inj:InjOn f (ball (0:ℂ) d)){V:Set M}(center:f 0∈V)(rim:∀z∈sphere (0:ℂ) d,f z∉V):
    connectedComponentIn V (f 0)⊆f '' closedBall (0:ℂ) d := by
  let U:=f '' ball (0:ℂ) d
  let K:=f '' closedBall (0:ℂ) d
  let g:=fun x:ball (0:ℂ) d=>f x
  have openG:=a_continuous_injective_map_from_any_open_plane_domain_into_any_complex_charted_surface_is_an_open_embedding isOpen_ball g
    (continuousOn_iff_continuous_domRestrict.mp (cont.mono ball_subset_closedBall)) (fun u v eq=>Subtype.ext (inj u.property v.property eq))
  have op:IsOpen U:=by
    have eq:range g=U:=by ext p;constructor
                          · rintro ⟨z,rfl⟩;exact ⟨z,z.property,rfl⟩
                          · rintro ⟨z,hz,rfl⟩;exact ⟨⟨z,hz⟩,rfl⟩
    exact eq ▸ openG.isOpen_range
  have cl:IsClosed K:=((isCompact_closedBall (0:ℂ) d).image_of_continuousOn cont).isClosed
  have uv:U⊆K:=image_mono ball_subset_closedBall
  let C:=connectedComponentIn V (f 0)
  have split:C⊆U∪Kᶜ:=by
    intro p hp
    by_cases pk:p∈K
    · obtain ⟨z,hz,rfl⟩:=pk
      rcases (mem_closedBall.mp hz).lt_or_eq with inside|edge
      · exact Or.inl ⟨z,mem_ball.mpr inside,rfl⟩
      · exact False.elim (rim z (mem_sphere.mpr edge) (connectedComponentIn_subset V _ hp))
    · exact Or.inr pk
  exact (isPreconnected_connectedComponentIn.subset_left_of_subset_union op cl.isOpen_compl
    (disjoint_left.mpr fun p pu pn=>pn (uv pu)) split ⟨f 0,mem_connectedComponentIn center,0,mem_ball_self dp,rfl⟩).trans uv
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_material_component_in_a_prescribed_window_cannot_exit_an_injected_parameter_disk_whose_rim_misses_the_window
