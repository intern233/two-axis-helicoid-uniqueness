import TwoAxisHelicoid.PaperTheShrinkingColumnMagnificationKeepsEveryBoundedTrueIntrinsicWindowBelowTheLimitingPlaneWhileThePositiveNormalizedShellPointDefeatsEveryFixedPhysicalPathBudget
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open scoped Topology RealInnerProductSpace ENNReal
theorem each_genuine_first_merger_either_has_a_simple_true_column_or_the_same_prescribed_one_sided_macroscopic_spiral_core_has_a_positive_height_point_on_a_normalized_bounded_shell_joined_inside_the_same_five_ball_disk_but_outside_its_expanding_intrinsic_window
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {m:E3}(flat:IsFlatBlowdownPlane D.atlas m 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν):
    let X:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
    let κ:=fun i=>surfaceCurvatureScale (fun p=>a i • s.position p)
    ∃n:E3,(n=m ∨ n= -m) ∧ ∃fn:IsFlatBlowdownPlane D.atlas n 0,∃w∈D.P,inner ℝ w n=0 ∧ ‖w‖=1 ∧
      ∃(d e:ℝ)(j:ℕ),0<d ∧ (e=1 ∨ e= -1) ∧ Odd j ∧ (∀r∈Ioc (0:ℝ) d,HasBasedMaterialMonodromyAtRealRay s ν a D.l w fn.1 r e j) ∧
      ∀{M:ℕ},24≤M → ∀slope>0,∃σ L C:ℝ,0<σ ∧ σ ≤ slope ∧ 0<L ∧ 1≤C ∧
      ∃(p:ℕ→s.carrier)(S:ℕ→ℝ),Tendsto S (D.l:Filter ℕ) atTop ∧
        Tendsto (fun i=>X i (p i)) (D.l:Filter ℕ) (𝓝 w) ∧ Tendsto (fun i=>κ i (p i)) (D.l:Filter ℕ) atTop ∧
        (∀ᶠ i in (D.l:Filter ℕ),Nonempty (OppositelyOrientedOriginalInterleavingSheets s ν (a i) (p i) (C/κ i (p i)) L M σ)) ∧
        (j=1 ∨ ∃(r:ℕ→ℝ)(q:ℕ→s.carrier),(∀i,r i∈Ioc (0:ℝ) d) ∧ Tendsto r (D.l:Filter ℕ) (𝓝 0) ∧
      Tendsto (fun i=>a i/r i) (D.l:Filter ℕ) (𝓝 0) ∧ Tendsto (fun i=>κ i (p i)*r i) (D.l:Filter ℕ) atTop ∧
      Tendsto (fun i=>dist (X i (p i)) w/r i) (D.l:Filter ℕ) (𝓝 0) ∧ Tendsto (fun i=>(S i)⁻¹/r i) (D.l:Filter ℕ) (𝓝 0) ∧
      let Z:=fun i (x:s.carrier)=>(r i)⁻¹ • (X i x-w)
      (∀ᶠ i in (D.l:Filter ℕ),∃D:Set s.carrier,IsOpen D ∧ IsPathConnected D ∧ p i∈D ∧ q i∈D ∧ MapsTo (Z i) D (ball 0 5) ∧
        (∃K:closedBall (0:ℂ) 1≃ₜclosure D,∀u:closedBall (0:ℂ) 1,u.val∈ball (0:ℂ) 1 ↔ (K u).val∈D) ∧
        (∃γ:Path (p i) (q i),∀t:unitInterval,γ t∈D) ∧ ‖Z i (q i)‖∈Ioo (7/4:ℝ) (15/8) ∧
        otherHalfLemmaBHMax 1/8 < inner ℝ (Z i (q i)) n ∧ ¬HasShortPhysicalPath (X i) (p i) (q i) (S i) ∧
        ENNReal.ofReal (S i/a i)≤riemannianEDistOf s.physicalInducedMetric (p i) (q i)) ∧
        ∀L>0,∀ε>0,∀ᶠ i in (D.l:Filter ℕ),¬HasShortPhysicalPath (Z i) (p i) (q i) L ∧
          ∀x:s.carrier,(HasShortPhysicalPath (Z i) (p i) x L ∨ riemannianEDistOf s.physicalInducedMetric (p i) x<ENNReal.ofReal (L*r i/a i)) → inner ℝ (Z i x) n<ε):=by
  intro X κ
  obtain ⟨n,ns,fn,w,ws,wl,wu,_,_,_,_,_,cores⟩:=one_sequence_of_genuine_first_merger_spiral_cores_has_divergent_curvature_and_absolute_companion_height_and_growing_one_sided_original_riemannian_balls D flat normal
  have wn:w≠0:=norm_ne_zero_iff.mp (wu.trans_ne one_ne_zero)
  obtain ⟨d,e,j,dp,sg,odd,owner,split⟩:=at_every_non_simple_genuine_column_the_two_opposite_height_excursions_on_each_prescribed_spherical_shell_and_any_sufficiently_near_original_seed_lie_together_in_one_path_connected_original_disk_inside_the_concentric_five_radius_ball s normal D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside wn ws wl fn
  refine ⟨n,ns,fn,w,ws,wl,wu,d,e,j,dp,sg,odd,owner,?_⟩
  intro M count slope sp
  obtain ⟨σ,L,C,σp,σs,Lp,Cb,p,S,grow,atw,curv,_,raw⟩:=cores count slope sp
  refine ⟨σ,L,C,σp,σs,Lp,Cb,p,S,grow,atw,curv,raw.mono (fun _ h=>h.2.2.1),?_⟩
  rcases split with simple|windows
  · exact Or.inl simple
  right
  have ceilings:=raw.mono (fun _ h q path=>(h.2.2.2 q path).2)
  obtain ⟨r,q,rp,rz,az,cz,pz,sz,closed⟩:=the_same_filter_of_an_expanding_one_sided_original_intrinsic_window_with_five_radius_material_disks_has_a_shrinking_secondary_scale_with_a_real_positive_height_shell_point_joined_to_its_high_curvature_core_inside_the_fixed_five_ball_but_beyond_its_whole_intrinsic_window s D.atlas.positive D.finer (D.marks.shrinks.mono_left D.finer) p S (fun i=>κ i (p i)) grow curv wl dp atw (raw.mono (fun _ h q path=>(h.2.2.2 q path).2)) (by
    intro v vr
    obtain ⟨α,αp,near⟩:=windows v vr
    filter_upwards [near,atw.eventually (ball_mem_nhds w αp)] with i choose hit
    obtain ⟨Ω,op,conn,pD,map,disk,points⟩:=choose (p i) (mem_ball.mp hit)
    obtain ⟨q,qD,rad,high⟩:=points 1 (Or.inl rfl)
    exact ⟨Ω,op,conn,pD,map,disk,q,qD,rad,by simpa only [one_mul,sub_zero] using high⟩)
  refine ⟨r,q,rp,rz,az,cz,pz,sz,closed,?_⟩
  apply every_bounded_intrinsic_window_of_the_shrinking_secondary_column_scale_stays_below_a_vanishing_height_and_the_positive_shell_witness_fails_every_fixed_normalized_physical_path_budget s D.atlas.positive (fun i=>(rp i).1) rz grow sz p q wl ceilings
  filter_upwards [closed] with i ⟨_,_,_,_,_,_,_,_,_,height,_,_⟩
  exact height
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.each_genuine_first_merger_either_has_a_simple_true_column_or_the_same_prescribed_one_sided_macroscopic_spiral_core_has_a_positive_height_point_on_a_normalized_bounded_shell_joined_inside_the_same_five_ball_disk_but_outside_its_expanding_intrinsic_window
