import TwoAxisHelicoid.PaperAtEveryDetachedFastRadialRecordTheSameOriginalPointHasBothSuperlinearCompanionAndSuperlinearExtrinsicDetoursOnEveryMaterialPath
import TwoAxisHelicoid.PaperEveryUnmarkedOriginalSurfaceHasAnActualBlowdownWithAUnitSphereCurvaturePointOrAnIsolatedCoreAndAFullUnitThicknessParallelNormalSlabUpToATangentPlane
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace Matrix
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- Under quadratic curvature decay, a single original end conjugate has
arbitrarily large values relative to radius on escaping points. Every
material path from any fixed core point to those same records must
also leave a ball of arbitrarily large relative radius. -/
theorem quadratic_curvature_decay_on_the_original_unmarked_minimal_punctured_torus_forces_joint_superlinear_companion_growth_and_extrinsic_path_detours_at_the_same_actual_escaping_points
    (s:PaperSurface){C R₀:ℝ}(positive:0<C)
    (cap:∀q:s.carrier,R₀≤‖coordinateToEuclidean (s.position q)‖ →
      ‖coordinateToEuclidean (s.position q)‖*surfaceCurvatureScale s.position q≤C):
    ∃(K:Set s.carrier)(Y R:s.carrier→RawSpatialCoordinates),IsCompact K ∧
      Continuous (coordinateToEuclidean ∘ R) ∧ (∀p,‖coordinateToEuclidean (R p)‖=1) ∧
      (∀p w,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p) w)) (coordinateToEuclidean (R p))=0) ∧
      (∀(p:ℂ→s.carrier)(u:ℂ),p u∉K → DifferentiableAt ℝ (s.position ∘ p) u →
        DifferentiableAt ℝ (Y ∘ p) u ∧ ∀w:ℂ,fderiv ℝ (Y ∘ p) u w= -(R (p u) ⨯₃ fderiv ℝ (s.position ∘ p) u w) ∧
        ‖coordinateToEuclidean (fderiv ℝ (Y ∘ p) u w)‖=‖coordinateToEuclidean (fderiv ℝ (s.position ∘ p) u w)‖) ∧
    ∃n:E3,‖n‖=1 ∧ ∃p:ℕ→s.carrier,∃k:Ultrafilter ℕ,(k:Filter ℕ)≤atTop ∧
      ∀(core:s.carrier)(H:ℝ),0<H →
      let X:=coordinateToEuclidean ∘ s.position
      ∀ᶠ i in (k:Filter ℕ),H<‖X (p i)‖ ∧ H*(1+‖X (p i)‖)< |inner ℝ n (coordinateToEuclidean (Y (p i)))| ∧
        ∀γ:Path core (p i),∃t,H*(1+‖X (p i)‖)<‖X (γ t)‖:=by
  let a:=fun i:ℕ=>1/((i:ℝ)+1)
  have pos(i:ℕ):0<a i:=by dsimp only [a];positivity
  have shrink:Tendsto a atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨φ,S,L,l,mono,_,_,_,_,fine,bl,rg,ht,off,⟨A⟩,_⟩:=paper_raw_blowdown_regular_atlas s a pos shrink
  have sh:=shrink.comp mono.tendsto_atTop
  obtain ⟨n,cent,_⟩:=every_actual_blowdown_of_an_unmarked_original_surface_has_a_central_plane_and_a_closed_parallel_flat_height_set s fine sh A bl rg ht off
  have core0:=quadratic_decay_implies_blowdown_S_subset_origin s positive cap A.positive sh bl
  obtain ⟨y,yr,leaf,_⟩:=(every_actual_blowdown_of_every_original_unmarked_surface_has_a_nonzero_singularity_or_an_entire_single_nonplanar_leaf_avoiding_every_flat_plane s fine sh A bl rg ht off).resolve_left (by rintro ⟨z,hz,ne⟩;exact ne (core0 hz))
  have miss:¬IsFlatBlowdownPlane A n (inner ℝ y n):=fun f=>(leaf y (A.mem_leaf_self y)).2 _ _ f rfl
  obtain ⟨K,Y,R,ck,rc,ru,ro,law,d,k,T,P,B,sd,f,_,bl',rg',ht',off',m,x,fc,unit,loc,p,b,bs,cv,mark⟩:=every_nonflat_leaf_of_an_unmarked_original_blowdown_yields_a_sharp_secondary_unit_record_at_a_genuine_singularity_or_at_the_foot_of_a_genuine_tangent_plane_to_the_unit_sphere s fine sh A bl rg ht off cent yr miss
  have iso:=quadratic_decay_implies_blowdown_S_subset_origin s positive cap B.positive sd bl'
  have nx:x≠0:=by intro h;rw [h,norm_zero] at unit;norm_num at unit
  obtain ⟨sgn,plane⟩:=loc.resolve_left (fun xs=>nx (iso xs))
  have pair:IsFlatBlowdownPlane B x 0 ∧ IsFlatBlowdownPlane B x 1:=by
    rcases sgn with rfl|rfl
    · refine ⟨fc,?_⟩
      simpa only [real_inner_self_eq_norm_sq,fc.1,one_pow] using plane
    · have central:IsFlatBlowdownPlane B (-m) 0:=by simpa only [neg_zero] using reversing_the_unit_normal_and_height_keeps_the_same_actual_blowdown_plane.mpr fc
      have minus:IsFlatBlowdownPlane B m (-1):=by simpa only [inner_neg_left,real_inner_self_eq_norm_sq,fc.1,one_pow] using plane
      exact ⟨central,by simpa only [neg_neg] using reversing_the_unit_normal_and_height_keeps_the_same_actual_blowdown_plane.mpr minus⟩
  let X:=coordinateToEuclidean ∘ s.position
  let F:=fun q=>inner ℝ n (coordinateToEuclidean (Y q))
  have mc:Tendsto (fun i=>b i*(d i*F (p i))) (k:Filter ℕ) (𝓝 1):=by
    simpa only [F,real_inner_smul_right] using mark
  refine ⟨K,Y,R,ck,rc,ru,ro,law,n,cent.1,p,k,f,?_⟩
  intro core H hp
  have posx:0< inner ℝ x x:=by rw [real_inner_self_eq_norm_sq,unit];norm_num
  have sep:=every_original_sequence_with_positive_limit_height_on_the_side_of_an_isolated_flat_plane_is_detached_in_every_bounded_observation_ball s f sd B bl' rg' ht' off' core (fun z hz=>iso hz) pair.1 zero_lt_one pair.2 posx p cv
  exact a_detached_fast_radial_record_simultaneously_has_superlinear_original_observations_and_superlinear_material_path_detours X F core B.positive (sd.mono_left f) bs unit cv mc sep H hp
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.quadratic_curvature_decay_on_the_original_unmarked_minimal_punctured_torus_forces_joint_superlinear_companion_growth_and_extrinsic_path_detours_at_the_same_actual_escaping_points
