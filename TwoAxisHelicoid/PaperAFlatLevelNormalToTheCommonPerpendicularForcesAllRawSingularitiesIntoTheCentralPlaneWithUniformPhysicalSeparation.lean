import TwoAxisHelicoid.PaperAnyActualRawLimitWithAFlatPlaneNormalToTheCommonPerpendicularMissesItsEntirePuncturedThirdAxis
import TwoAxisHelicoid.PaperRawSingularSetCommonUniformHeight
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function Complex InnerProductSpace Matrix
open scoped Topology RealInnerProductSpace ContDiff Matrix
/-- If the actual atlas admits a flat level normal to the common perpendicular,
all its curvature singularities lie in the central plane. Any two distinct
singularities are separated in proportion to their radial scale. -/
theorem a_third_axis_flat_normal_forces_all_original_blowdown_singularities_to_be_coplanar_and_uniformly_separated
    (s:PaperSurface)(horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position)
    {a:ℕ→ℝ}(sh:Tendsto a atTop (𝓝 0)){l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ n in atTop,∃q:s.carrier,a n • coordinateToEuclidean (s.position q)∈V ∧
      B<surfaceCurvatureScale (fun w=>a n • s.position w) q)
    (reg:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ n in atTop,∀q:s.carrier,a n • coordinateToEuclidean (s.position q)∈V →
      surfaceCurvatureScale (fun w=>a n • s.position w) q≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ n in atTop,∃q:s.carrier,a n • coordinateToEuclidean (s.position q)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀q:s.carrier,a i • coordinateToEuclidean (s.position q)∉V)
    {c:ℝ}(plane:IsFlatBlowdownPlane A e2 c):
    (∀z∈S,inner ℝ z e2=0) ∧
    ∃δ>0,∀z∈S,z≠0 → ∀w∈S,w≠z → δ*‖z‖≤dist w z:=by
  have central(z:E3)(sz:z∈S):inner ℝ z e2=0:=by
    by_cases nz:z=0
    · rw [nz,inner_zero_left]
    by_contra nt
    let t:=inner ℝ z e2
    have fp:=a_known_affine_flat_plane_forces_the_entire_parallel_level_at_every_nonzero_singularity
      s finer sh A blow reg hits outside A.closedL plane z sz nz
    have hitLevel:inner ℝ (coordinateToEuclidean ![0,t,0]) e2=t:=by simp [e2,PiLp.inner_apply,Fin.sum_univ_three]
    exact a_flat_level_with_third_axis_normal_excludes_all_nonzero_material_points_on_that_axis
      s horizontal vertical sh finer A blow reg hits outside plane nt (fp.2.1 hitLevel)
  refine ⟨central,?_⟩
  by_cases existsNz:∃o∈S,o≠0
  · obtain ⟨N,nc,un,orth⟩:=punctured_minimal_immersion_continuous_unit_normal
      s.topologicalType s.smooth s.immersion s.minimal
    obtain ⟨n,unit,all⟩:=raw_nonzero_singularities_share_complete_parallel_physical_planes
      nc un orth a sh finer A blow reg hits outside existsNz
    obtain ⟨o,so,nz⟩:=existsNz
    obtain ⟨x,xr,_,_,leaf,cl⟩:=all o so nz
    have fp:=A.physical_full_plane_is_flat A.closedL xr unit leaf cl
    have par:=flat_blowdown_planes_parallel paper_unconditional_one_sided_disk_estimate s a sh finer A
      blow reg hits outside fp plane
    have lower(z:E3)(sz:z∈S):inner ℝ n z=0:=by
      rcases par with e|e
      · rw [e,real_inner_comm];exact central z sz
      · rw [e,inner_neg_left]
        exact (congrArg Neg.neg (show inner ℝ e2 z=0 from (real_inner_comm _ _).trans (central z sz))).trans neg_zero
    have models(z:E3)(sz:z∈S)(nz:z≠0):∃x∈L \ S,HasPuncturedMinimalDiskAt (A.leaf x) z ∧
        A.leaf x={y:E3|inner ℝ n y=inner ℝ n z} \ S:=by
      obtain ⟨x,xr,disk,_,lev,_⟩:=all z sz nz
      exact ⟨x,xr,disk,lev⟩
    obtain ⟨δ,B,dp,_,gap⟩:=raw_short_singular_secants_of_prescribed_plane_normal s a sh finer A
      blow reg hits outside unit models
    refine ⟨δ,dp,?_⟩
    intro z sz nz w sw ne
    by_contra! near
    have e:=gap z sz nz w sw near
    rw [inner_sub_right,lower w sw,lower z sz,sub_self,abs_zero,mul_zero] at e
    exact ne (dist_le_zero.mp e)
  · exact ⟨1,one_pos,fun z sz nz=>False.elim (existsNz ⟨z,sz,nz⟩)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_third_axis_flat_normal_forces_all_original_blowdown_singularities_to_be_coplanar_and_uniformly_separated
