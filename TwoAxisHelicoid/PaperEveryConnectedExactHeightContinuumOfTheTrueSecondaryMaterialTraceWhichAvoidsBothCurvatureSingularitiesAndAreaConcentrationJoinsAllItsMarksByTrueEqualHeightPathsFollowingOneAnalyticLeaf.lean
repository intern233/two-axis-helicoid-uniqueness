import TwoAxisHelicoid.PaperAtAnyTrueCurvatureRegularNonconcentrationPointTheEntireExactHorizontalLevelOfTheSecondaryMaterialTraceIsLocallyPathConnectedInsideArbitrarilySmallPhysicalWindows
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff ENNReal unitInterval
/-- An actual exact-height continuum may start without a path parametrization.
Where all of its marks are regular and have locally finite original area, its
points can be joined at precisely that height by one continuous true spatial
trace following genuine analytic leaf germs in any prescribed open window. -/
theorem a_preconnected_equal_height_part_of_the_true_material_trace_avoiding_curvature_singularities_and_area_concentration_has_actual_constant_height_paths_following_genuine_limit_disk_germs_inside_each_prescribed_open_window
    (s:PaperSurface)(q:ℕ→s.carrier){b:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(bp:∀i,0<b i)
    {ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)(n:E3)(h:ℝ):
    let Y:=fun i=>centeredCurvatureDilation s.position (q i) (b i)
    let Z:=fun i v=>coordinateToEuclidean (Y i v)
    let L:=materialSetTrace l (fun i=>range (Z i))
    let C:=areaConcentrationSet (fun i U=>(ENNReal.ofReal (b i))^2*s.physicalRiemannianArea (Z i ⁻¹' U)) (l:Filter ℕ)
    let Reg:={x:E3|∃R>0,∃B:ℝ,∀ᶠ i in (l:Filter ℕ),∀v:s.carrier,dist (Z i v) x<R → surfaceCurvatureScale (Y i) v≤B}
    ∀K:Set E3,IsPreconnected K → K⊆L ∩ (Reg\C) ∩ {z:E3|inner ℝ n z=h} →
      ∀U:Set E3,IsOpen U → K⊆U → ∀x∈K,∀y∈K,∃γ:Path x y,
        (∀t:I,γ t∈L ∩ U ∩ (Reg\C) ∩ {z:E3|inner ℝ n z=h}) ∧
        ∀t:I,∃Q:CenteredOriginalLimitDisk s q b l,coordinateToEuclidean (Q.position 0)=γ t ∧
          Filter.map γ (𝓝 t) ≤ Filter.map (coordinateToEuclidean ∘ Q.position) (𝓝 (0:ℂ)) := by
  intro Y Z L C Reg K conn ks U op ku x xk y yk
  have opens:IsOpen Reg:=by
    apply Metric.isOpen_iff.mpr
    rintro z ⟨R,rp,B,cap⟩
    refine ⟨R/2,half_pos rp,?_⟩
    intro w near
    refine ⟨R/2,half_pos rp,B,?_⟩
    filter_upwards [cap] with i bd p pc
    have step:=dist_triangle (Z i p) w z
    exact bd p (step.trans_lt (by linarith only [pc,mem_ball.mp near]))
  let V:=U ∩ (Reg\C)
  have vo:IsOpen V:=op.inter (opens.sdiff (areaConcentrationSet_closed _ _))
  let A:=L ∩ V ∩ {z:E3|inner ℝ n z=h}
  have kv(z:K):z.val∈V:=⟨ku z.property,(ks z.property).1.2⟩
  have ka(z:K):z.val∈A:=⟨⟨(ks z.property).1.1,kv z⟩,(ks z.property).2⟩
  have travel(z:K):∀ᶠ w:K in 𝓝 z,JoinedIn A z.val w.val:=by
    have hz:=ks z.property
    have go:=any_two_sufficiently_nearby_equal_height_points_of_the_true_spatial_trace_are_joined_to_its_mark_by_an_exact_level_path_inside_any_requested_window_around_a_regular_nonconcentration_point s q finer bp normal z n hz.1.1 hz.1.2.1 hz.1.2.2 V (vo.mem_nhds (kv z))
    have incl:Tendsto (Subtype.val:K→E3) (𝓝 z) (𝓝[L] z.val):=tendsto_nhdsWithin_iff.mpr ⟨continuous_subtype_val.continuousAt,Eventually.of_forall fun w=>(ks w.property).1.1⟩
    filter_upwards [incl.eventually go] with w eq
    have wz:inner ℝ n w.val=inner ℝ n z.val:=(show inner ℝ n w.val=h from (ks w.property).2).trans (show inner ℝ n z.val=h from hz.2).symm
    apply (eq wz).mono
    intro a aa
    exact ⟨aa.1,aa.2.trans (show inner ℝ n z.val=h from hz.2)⟩
  let B:Set K:={z|JoinedIn A x z.val}
  have cl:IsClopen B:=by
    constructor
    · apply isOpen_compl_iff.mp
      apply isOpen_iff_mem_nhds.mpr
      intro z nz
      filter_upwards [travel z] with w reach
      intro yes
      exact nz ((show JoinedIn A x w.val from yes).trans reach.symm)
    · apply isOpen_iff_mem_nhds.mpr
      intro z ok
      filter_upwards [travel z] with w reach
      exact (show JoinedIn A x z.val from ok).trans reach
  let _:PreconnectedSpace K:=isPreconnected_iff_preconnectedSpace.mp conn
  have full:B=univ:=cl.eq_univ ⟨⟨x,xk⟩,JoinedIn.refl (ka ⟨x,xk⟩)⟩
  have both:JoinedIn A x y:=show (⟨y,yk⟩:K)∈B from full ▸ mem_univ _
  obtain ⟨γ,stay⟩:=both
  refine ⟨γ,fun t=>⟨⟨⟨(stay t).1.1,(stay t).1.2.1⟩,(stay t).1.2.2⟩,(stay t).2⟩,?_⟩
  intro t
  have row:=stay t
  obtain ⟨Q,center⟩:=every_curvature_regular_spatial_point_in_the_true_material_trace_of_arbitrary_original_translations_and_dilations_is_the_center_of_a_genuine_analytic_limit_disk s q finer bp (γ t) row.1.1 row.1.2.2.1
  let F:=coordinateToEuclidean ∘ Q.position
  have at0:F 0=γ t:=center
  have gd:=Q.at_a_curvature_regular_point_outside_actual_area_concentration_the_whole_material_spatial_trace_has_exactly_its_analytic_disk_germ finer bp normal (mem_ball_self Q.positive) (show F 0∈Reg from at0 ▸ row.1.2.2.1) (show F 0∉C from at0 ▸ row.1.2.2.2)
  change 𝓝[L] (F 0)=Filter.map F (𝓝 (0:ℂ)) at gd
  rw [at0] at gd
  refine ⟨Q,center,?_⟩
  change Filter.map γ (𝓝 t) ≤ Filter.map F (𝓝 (0:ℂ))
  rw [←gd]
  exact tendsto_nhdsWithin_iff.mpr ⟨γ.continuous.continuousAt,Eventually.of_forall fun u=>(stay u).1.1⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_preconnected_equal_height_part_of_the_true_material_trace_avoiding_curvature_singularities_and_area_concentration_has_actual_constant_height_paths_following_genuine_limit_disk_germs_inside_each_prescribed_open_window
