import TwoAxisHelicoid.PaperUniformLocalInverseChordBoundsForTheTruePhysicalExponentialOnLargeNormalBallsAtCurvatureNormalizedOriginalCenters
import TwoAxisHelicoid.PaperEveryCurvatureBoundedPointedZoomCenteredAtANonzeroOriginalSingularityHasDivergingRelativeScaleAndExhaustsAllNormalDisks
import TwoAxisHelicoid.PaperAUnitCurvatureDiskInThePointedMaterialTraceActuallyCrossesBothSidesOfEveryPlaneNearItsMarkedOrigin
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold Bundle
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Analysis

/-- Compact spatial sets meet only uniformly finitely many points of each fiber of a proper
plane parametrization with uniform local inverse chord estimates on compact parameter disks. -/
theorem uniform_fiber_multiplicity_on_compact_windows_of_a_proper_locally_inverse_lipschitz_plane
    (F:ℂ→E3)(proper:IsProperMap F)
    (inv:∀R>0,∃η>0,∀u∈ball (0:ℂ) R,∀v∈ball (0:ℂ) R,dist v u<η → dist v u≤80*dist (F v) (F u)):
    ∀K:Set E3,IsCompact K→∃N:ℕ,∀y∈K,Nonempty ((F ⁻¹' {y}) ↪ Fin N):=by
  classical
  intro K ck
  have compact:=proper.isCompact_preimage ck
  obtain ⟨R,rp,all⟩:=compact.isBounded.subset_ball_lt 0 (0:ℂ)
  obtain ⟨η,ep,separate⟩:=inv R rp
  obtain ⟨T,_,fin,cover⟩:=compact.finite_cover_balls (half_pos ep)
  let _:=fin.fintype
  refine ⟨Fintype.card T,?_⟩
  intro y yk
  let S:=F ⁻¹' {y}
  have here(z:S):z.1∈F ⁻¹' K:=by
    have h:F z.1=y:=z.2
    change F z.1∈K
    rw [h];exact yk
  have assign(z:S):∃t:T,dist z.1 t.1<η/2:=by
    obtain ⟨t,is⟩:=mem_iUnion.mp (cover (here z))
    obtain ⟨ht,near⟩:=mem_iUnion.mp is
    exact ⟨⟨t,ht⟩,near⟩
  choose f near using assign
  have inj:Injective f:=by
    intro z w eq
    have a:=near z
    rw [eq] at a
    have close:dist z.1 w.1<η:=by linarith only [a,near w,dist_triangle_right z.1 w.1 (f w).1]
    have sep:=separate w.1 (all (here w)) z.1 (all (here z)) close
    have same:F z.1=F w.1:=(show F z.1=y from z.2).trans (show F w.1=y from w.2).symm
    rw [same,dist_self,mul_zero] at sep
    exact Subtype.ext (dist_le_zero.mp sep)
  exact ⟨(⟨f,inj⟩:S ↪ T).trans (Fintype.equivFin T).toEmbedding⟩

/-- The blowup attainable from every material sample at a nonzero spatial singularity has a
proper whole-plane parametrization, locally bi-Lipschitz, with uniformly bounded multiplicity
on compact windows and actual minimal support on both sides of every plane near the origin. -/
theorem the_entire_pointed_spatial_trace_at_every_original_nonzero_singularity_is_a_proper_locally_bilipschitz_geodesic_plane_of_uniformly_finite_local_multiplicity
    (s:PaperSurface){a:ℕ→ℝ}(ap:∀i,0<a i)(shr:Tendsto a atTop (𝓝 0))(z:E3)(nz:z≠0)
    (sing:∀V∈𝓝 z,∀H:ℝ,∀ᶠ i in atTop,∃w:s.carrier,a i • coordinateToEuclidean (s.position w)∈V ∧
      H<surfaceCurvatureScale (fun p=>a i • s.position p) w)
    (p:ℕ→s.carrier)(hit:Tendsto (fun i=>a i • coordinateToEuclidean (s.position (p i))) atTop (𝓝 z)):
    let X:=coordinateToEuclidean ∘ s.position
    ∃(ι:ℕ→ℕ)(q:ℕ→s.carrier)(b:ℕ→ℝ),Tendsto ι atTop atTop ∧
      Tendsto (fun j=>a (ι j) • X (q j)) atTop (𝓝 z) ∧
      (∀j,HasShortPhysicalPath (fun v=>a (ι j) • X v) (p (ι j)) (q j) (1/((j:ℝ)+1))) ∧
      Tendsto (fun j=>b j/a (ι j)) atTop atTop ∧
      let Y:=fun j (v:s.carrier)=>b j • (s.position v-s.position (q j))
      let Z:=fun j (v:s.carrier)=>b j • (X v-X (q j))
      (∀j,0<b j ∧ surfaceCurvatureScale (Y j) (q j)=1) ∧
      (∀R>0,∀ᶠ j in atTop,∀v:s.carrier,‖Z j v‖<R → surfaceCurvatureScale (Y j) v≤2) ∧
      ∀l:Ultrafilter ℕ,(l:Filter ℕ)≤atTop→∃F:ℂ→E3,IsProperMap F ∧
        range F=materialSetTrace l (fun j=>range (Z j)) ∧ F 0=0 ∧
        TendstoLocallyUniformly (fun j=>s.pointedPhysicalExponential (q j) (b j)) F (l:Filter ℕ) ∧
        (∀R>0,∃η>0,∀u∈ball (0:ℂ) R,∀v∈ball (0:ℂ) R,dist v u<η →
          dist v u≤80*dist (F v) (F u) ∧ dist (F v) (F u)≤Real.exp (2*R)*dist v u) ∧
        (∀K:Set E3,IsCompact K→∃N:ℕ,∀y∈K,Nonempty ((F ⁻¹' {y}) ↪ Fin N)) ∧
        ∀m:E3,‖m‖=1→∀r>0,∃v:ℂ,‖F v‖<r ∧ 0 < inner ℝ (F v) m:=by
  intro X
  obtain ⟨ι,q,b,it,qz,short,unit,cur,all⟩:=every_original_material_sequence_approaching_a_nonzero_singularity_has_a_complete_pointed_spatial_trace_properly_parametrized_by_one_geodesic_plane s ap shr z nz sing p hit
  have sing'(V:Set E3)(nv:V∈𝓝 z)(H:ℝ):∀ᶠ j in atTop,∃w:s.carrier,a (ι j) • X w∈V ∧ H<surfaceCurvatureScale (fun p=>a (ι j) • s.position p) w:=it.eventually (sing V nv H)
  obtain ⟨cg,normal⟩:=curvature_control_in_a_unit_pointed_window_at_a_nonzero_original_singularity_forces_scale_separation_and_exhaustion_by_normal_balls s (a:=a ∘ ι) (fun j=>ap _) (shr.comp it) z nz sing' q qz b (fun j=>(unit j).1) (cur 1 zero_lt_one)
  refine ⟨ι,q,b,it,qz,short,cg,?_⟩
  intro Y Z
  refine ⟨unit,cur,?_⟩
  intro l finer
  obtain ⟨F,proper,support,zero,limit,up⟩:=all l finer
  have cv(u:ℂ):Tendsto (fun j=>s.pointedPhysicalExponential (q j) (b j) u) (l:Filter ℕ) (𝓝 (F u)):=
    (limit.tendstoLocallyUniformlyOn (s:=(univ:Set ℂ))).tendsto_at (mem_univ u)
  have inv(R:ℝ)(rp:0<R):∃η>0,∀u∈ball (0:ℂ) R,∀v∈ball (0:ℂ) R,dist v u<η → dist v u≤80*dist (F v) (F u):=by
    obtain ⟨η,ep,T,tp,ready⟩:=genuine_physical_exponentials_have_a_uniform_local_inverse_chord_bound_on_a_fixed_normal_disk_with_bounded_surrounding_spatial_curvature R rp
    refine ⟨η,ep,?_⟩
    intro u iu v iv close
    apply le_of_tendsto_of_tendsto tendsto_const_nhds (((cv v).dist (cv u)).const_mul 80)
    filter_upwards [(normal (R+1) (by linarith)).filter_mono finer,(cur T tp).filter_mono finer] with j n c
    exact ready s (q j) (b j) (unit j).1 n c u iu v iv close
  refine ⟨F,proper,support,zero,limit,?_,uniform_fiber_multiplicity_on_compact_windows_of_a_proper_locally_inverse_lipschitz_plane F proper inv,?_⟩
  · intro R rp
    obtain ⟨η,ep,lo⟩:=inv R rp
    exact ⟨η,ep,fun u iu v iv close=>⟨lo u iu v iv close,up R rp v iv u iu⟩⟩
  · intro m hm r rp
    have identify(j:ℕ)(w:s.carrier):coordinateToEuclidean (centeredCurvatureDilation s.position (q j) (b j) w)=Z j w:=by
      simp only [centeredCurvatureDilation,Z,X,comp_apply,map_smul,map_sub]
    have bd:∀ᶠ j in (l:Filter ℕ),∀w:s.carrier,‖coordinateToEuclidean (centeredCurvatureDilation s.position (q j) (b j) w)‖≤1 →
        surfaceCurvatureScale (centeredCurvatureDilation s.position (q j) (b j)) w≤2:=by
      filter_upwards [(cur 2 (by norm_num)).filter_mono finer] with j cj w near
      rw [identify] at near
      exact cj w (by linarith)
    obtain ⟨y,hy,window,side⟩:=the_full_trace_of_a_pointed_unit_curvature_original_blowup_crosses_every_oriented_plane_at_the_center_in_each_window s l q b (fun j=>(unit j).1) (fun j=>(unit j).2) bd m hm r rp
    have eq(j:ℕ):coordinateToEuclidean ∘ centeredCurvatureDilation s.position (q j) (b j)=Z j:=funext (identify j)
    simp only [eq] at hy
    have hy':y∈range F:=support.symm ▸ (show y∈materialSetTrace l (fun i=>range (Z i)) from hy)
    obtain ⟨v,rfl⟩:=hy'
    exact ⟨v,window,side⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.uniform_fiber_multiplicity_on_compact_windows_of_a_proper_locally_inverse_lipschitz_plane
#print axioms TwoAxisHelicoid.Paper.the_entire_pointed_spatial_trace_at_every_original_nonzero_singularity_is_a_proper_locally_bilipschitz_geodesic_plane_of_uniformly_finite_local_multiplicity
