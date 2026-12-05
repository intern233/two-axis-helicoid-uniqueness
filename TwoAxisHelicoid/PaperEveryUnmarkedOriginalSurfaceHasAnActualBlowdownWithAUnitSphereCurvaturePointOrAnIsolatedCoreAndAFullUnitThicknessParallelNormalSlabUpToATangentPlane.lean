import TwoAxisHelicoid.PaperEveryNonflatLeafOfAnUnmarkedOriginalBlowdownHasASharpSecondaryUnitRadialRecordAtATrueSingularityOrAtTheFootOfATrueSphereTangentPlane
import TwoAxisHelicoid.PaperOnAnIsolatedCoreBlowdownTheEntireClosedSlabBetweenAnyTwoActualParallelPlanesHasOnlyFlatMaterialAndUniformlyParallelOriginalNormalLines
import TwoAxisHelicoid.PaperClosedDirectionsQuadraticCurvatureDichotomy
import TwoAxisHelicoid.PaperEveryGenuineBlowdownOfEveryUnmarkedSurfaceHasANonzeroSingularityOrASingleLeafAvoidingAllOfItsFlatPlanes
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace Matrix
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- Every original unmarked properly embedded minimal punctured torus
has a genuine shrinking blowdown with either a curvature point on the
unit sphere, or precisely its core singular and an entire unit-thickness
parallel-material slab from the central plane to a sphere-tangent plane. -/
theorem every_unmarked_original_minimal_punctured_torus_has_an_actual_blowdown_with_a_unit_sphere_singularity_or_an_isolated_core_and_a_unit_thickness_parallel_normal_slab_ending_at_the_tangent_plane
    (s:PaperSurface):
    ∃(d:ℕ→ℝ)(k:Ultrafilter ℕ)(T P:Set E3)(B:BlowdownRegularAtlas s d k T P),
      Tendsto d atTop (𝓝 0) ∧ (k:Filter ℕ)≤atTop ∧ (0:E3)∈T ∧
      (∀x∈T,∀V∈𝓝 x,∀C:ℝ,∀ᶠ i in atTop,∃p:s.carrier,d i • coordinateToEuclidean (s.position p)∈V ∧ C<surfaceCurvatureScale (fun q=>d i • s.position q) p) ∧
      (∀x∉T,∃V∈𝓝 x,∃C:ℝ,∀ᶠ i in atTop,∀p:s.carrier,d i • coordinateToEuclidean (s.position p)∈V → surfaceCurvatureScale (fun q=>d i • s.position q) p≤C) ∧
      (∀x∈P,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,d i • coordinateToEuclidean (s.position p)∈V) ∧
      (∀x∉P,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,d i • coordinateToEuclidean (s.position p)∉V) ∧
      ∃n:E3,IsFlatBlowdownPlane B n 0 ∧
        ((∃x∈T,‖x‖=1) ∨ (T={0} ∧ IsFlatBlowdownPlane B n 1 ∧
          (∀y∈P,inner ℝ y n∈Icc 0 1 → IsFlatBlowdownPlane B n (inner ℝ y n)) ∧
          ∀(N:E3→E3),IsGeometricUnitNormalField s.image N → ∀K:Set E3,IsCompact K → (0:E3)∉K →
            (∀v∈K,inner ℝ v n∈Icc 0 1) → ∀ε>0,
              let X:=coordinateToEuclidean ∘ s.position
              ∀ᶠ i in (k:Filter ℕ),∀p:s.carrier,d i • X p∈K → ‖N (X p)-n‖<ε ∨ ‖N (X p)+n‖<ε)):=by
  rcases closed_directions_have_uniform_decay_or_a_raw_unit_singularity s univ isClosed_univ with bounded|singular
  · obtain ⟨C,cp,R,_,cover⟩:=bounded
    have cap(q:s.carrier)(far:R≤‖coordinateToEuclidean (s.position q)‖):‖coordinateToEuclidean (s.position q)‖*surfaceCurvatureScale s.position q≤C:=cover q far (mem_univ _)
    let a:=fun i:ℕ=>1/((i:ℝ)+1)
    have positive(i:ℕ):0<a i:=by dsimp only [a];positivity
    have shr:Tendsto a atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨φ,S,L,l,mono,_,_,_,_,fine,bl,rg,ht,off,⟨A⟩,_⟩:=paper_raw_blowdown_regular_atlas s a positive shr
    have sh:=shr.comp mono.tendsto_atTop
    obtain ⟨n,cent,_⟩:=every_actual_blowdown_of_an_unmarked_original_surface_has_a_central_plane_and_a_closed_parallel_flat_height_set s fine sh A bl rg ht off
    have core:=quadratic_decay_implies_blowdown_S_subset_origin s cp cap A.positive sh bl
    obtain ⟨y,yr,leaf,_⟩:=(every_actual_blowdown_of_every_original_unmarked_surface_has_a_nonzero_singularity_or_an_entire_single_nonplanar_leaf_avoiding_every_flat_plane s fine sh A bl rg ht off).resolve_left (by rintro ⟨z,hz,ne⟩;exact ne (core hz))
    have miss:¬IsFlatBlowdownPlane A n (inner ℝ y n):=fun f=>(leaf y (A.mem_leaf_self y)).2 _ _ f rfl
    obtain ⟨_,_,_,_,_,_,_,_,d,k,T,P,B,sd,f,zero,bl',rg',ht',off',m,x,fc,norm,loc,_⟩:=every_nonflat_leaf_of_an_unmarked_original_blowdown_yields_a_sharp_secondary_unit_record_at_a_genuine_singularity_or_at_the_foot_of_a_genuine_tangent_plane_to_the_unit_sphere s fine sh A bl rg ht off cent yr miss
    have iso:=quadratic_decay_implies_blowdown_S_subset_origin s cp cap B.positive sd bl'
    have nx:x≠0:=by intro h;rw [h,norm_zero] at norm;norm_num at norm
    obtain ⟨angle,plane⟩:=loc.resolve_left (fun xs=>nx (iso xs))
    have pair:IsFlatBlowdownPlane B x 0 ∧ IsFlatBlowdownPlane B x 1:=by
      rcases angle with rfl|rfl
      · refine ⟨fc,?_⟩
        simpa only [real_inner_self_eq_norm_sq,fc.1,one_pow] using plane
      · have central:IsFlatBlowdownPlane B (-m) 0:=by simpa only [neg_zero] using reversing_the_unit_normal_and_height_keeps_the_same_actual_blowdown_plane.mpr fc
        have minus:IsFlatBlowdownPlane B m (-1):=by simpa only [inner_neg_left,real_inner_self_eq_norm_sq,fc.1,one_pow] using plane
        exact ⟨central,by simpa only [neg_neg] using reversing_the_unit_normal_and_height_keeps_the_same_actual_blowdown_plane.mpr minus⟩
    have equal:T={0}:=Subset.antisymm iso (singleton_subset_iff.mpr zero)
    obtain ⟨flat,norms⟩:=an_unmarked_blowdown_with_only_its_core_singular_has_only_genuine_flat_planes_between_any_two_parallel_flat_levels_and_uniform_parallel_original_normals_on_every_compact_subslab_away_from_zero s f sd B bl' rg' ht' off' pair.1 (fun _ h=>iso h) pair.1 pair.2
    exact ⟨d,k,T,P,B,sd,f,zero,bl',rg',ht',off',x,pair.1,Or.inr ⟨equal,pair.2,flat,norms⟩⟩
  · obtain ⟨d,T,P,k,_,sd,_,_,zero,_,fine,bl,rg,ht,off,⟨B⟩,x,xs,_,xu⟩:=singular
    obtain ⟨n,central,_⟩:=every_actual_blowdown_of_an_unmarked_original_surface_has_a_central_plane_and_a_closed_parallel_flat_height_set s fine sd B bl rg ht off
    exact ⟨d,k,T,P,B,sd,fine,zero,bl,rg,ht,off,n,central,Or.inl ⟨x,xs,xu⟩⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_unmarked_original_minimal_punctured_torus_has_an_actual_blowdown_with_a_unit_sphere_singularity_or_an_isolated_core_and_a_unit_thickness_parallel_normal_slab_ending_at_the_tangent_plane
