import TwoAxisHelicoid.PaperEveryOriginalMarkInAnyBoundedPhysicalHeightSlabAndBeyondOneActualCylinderLiesInTheInteriorOfAnInfiniteOrderedSpiralWithArbitraryPrescribedLogarithmicRadialAndAngularMargins
import TwoAxisHelicoid.PaperEveryTrueOriginalCylinderSupportingMarkInsideAnInfiniteOrderedMaterialSpiralForcesAnAngularCriticalPointOfItsActualCanonicalLogarithmicHeightAtTheMarkedParameter
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology RealInnerProductSpace ContDiff Manifold

theorem nonfillability_of_the_original_surface_forces_arbitrarily_remote_genuine_angular_critical_marks_at_any_radial_and_angular_depth_of_ordered_infinite_original_spirals_in_its_fixed_plane
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){m:E3}(un:‖m‖=1)
    (fixed:originalPlaneNormalLimitAtAllScales (coordinateToEuclidean ∘ s.position) (N ∘ coordinateToEuclidean ∘ s.position) m)
    {S₀:ChartedSpace ℂ s.image}(hS:IsComplexStructureOf s.image N S₀)
    (no:letI:=S₀
      ¬∃T:ChartedSpace ℂ (OnePoint s.image),letI:=T
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint s.image) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:s.image→OnePoint s.image)):
    let X:=coordinateToEuclidean ∘ s.position
    let P:=concentrationPlaneProjection un
    ∃J:Set ℝ,J.Countable ∧ ∀c∉J,∀B≥1,∃η>0,∀ε∈Ioc (0:ℝ) η,∀ζ>0,∀S≥1,∀ρ:ℝ,∀rb:ρ∈Ioc (1:ℝ) S,
      ∀A:ℝ,0<A→A+1<B→∀K:ℝ,∃p:s.carrier,
      let R:=‖X p-c • m‖
      let a:=ρ/R
      let Y:=fun q:s.carrier=>a • X q
      let H:=fun q:s.carrier=>inner ℝ (Y q) m
      K<R ∧ inner ℝ (X p) m=c ∧ 0<a ∧ ∃(t:Icc (0:ℝ) B)(F:C(Ici (1:ℝ) × Icc (0:ℝ) B,s.carrier)),
      let h:=originalInfiniteSpiralLogHeight s F a m
      let z:ℂ:=⟨Real.log ρ,2*Real.pi*t.val⟩
      t.val∈Ico A (A+1) ∧ F (⟨ρ,rb.1.le⟩,t)=p ∧ IsClosedEmbedding F ∧ IsProperMap F ∧
      (∀r y,P (Y (F (r,y)))=r.val • orientationRay (y.val:OrientationCircle) ∧ (r.val≤S→|H (F (r,y))|<ζ) ∧
        surfaceCurvatureScale s.position (F (r,y))<ε*(a/r.val) ∧ (‖N (X (F (r,y)))-m‖<ε ∨ ‖N (X (F (r,y)))+m‖<ε)) ∧
      ((∀(r:Ici (1:ℝ))(y y':Icc (0:ℝ) B),y'.val=y.val+1→H (F (r,y))<H (F (r,y'))) ∨ (∀(r:Ici (1:ℝ))(y y':Icc (0:ℝ) B),y'.val=y.val+1→H (F (r,y'))<H (F (r,y)))) ∧
      AnalyticAt ℝ h z ∧ fderiv ℝ h z I=0:=by
  intro X P
  obtain ⟨J,count,deep⟩:=nonfillability_forces_arbitrarily_far_supporting_circles_on_every_generic_actual_height_plane_with_the_nearby_material_level_entirely_outside_the_circle (show IsEmbeddedMinimalPuncturedTorus s.image from ⟨s,rfl⟩) normal hS no m un
  refine ⟨J,count,?_⟩
  intro c gen B turn
  obtain ⟨η,ηp,all⟩:=every_far_point_in_any_bounded_original_height_slab_lies_at_any_chosen_radial_depth_and_within_any_full_phase_interval_of_a_true_infinite_original_ordered_spiral s normal un fixed B turn
  refine ⟨min η (1/16),lt_min ηp (by norm_num),?_⟩
  intro ε eb ζ zp S s1 ρ rb A bot top K
  have ρp:0<ρ:=zero_lt_one.trans rb.1
  obtain ⟨R₀,R₀p,go⟩:=all ε ⟨eb.1,eb.2.trans (min_le_left _ _)⟩ ζ zp S s1 ρ rb.1.le rb.2 A ⟨bot.le,by linarith only [top]⟩ |c|
  obtain ⟨x,⟨p,eq⟩,far,equal,δ,δp,support⟩:=deep c gen (max K R₀)
  have xp:X p=x:=eq
  have ph:inner ℝ (X p) m=c:=xp ▸ equal
  change max K R₀<‖x-c • m‖ at far
  let R:=‖X p-c • m‖
  let a:=ρ/R
  have outer:R₀<R:=(le_max_right _ _).trans_lt (xp ▸ far)
  have choose:=go p (le_of_eq (congrArg abs ph)) (by rwa [ph])
  dsimp only at choose
  rw [ph] at choose
  obtain ⟨ap,t,ang,F,mark,emb,proper,field,order,_⟩:=choose
  refine ⟨p,(le_max_left _ _).trans_lt (xp ▸ far),ph,ap,t,F,ang,mark,emb,proper,fun r y=>⟨(field r y).1,(field r y).2.2.1,(field r y).2.2.2.2⟩,order,?_⟩
  let r:Ici (1:ℝ):=⟨ρ,rb.1.le⟩
  have tr:t.val∈Ioo 0 B:=⟨bot.trans_le ang.1,ang.2.trans top⟩
  let z:ℂ:=⟨Real.log ρ,2*Real.pi*t.val⟩
  have kp:0<2*Real.pi:=by positivity
  have openz:z∈originalInfiniteSpiralLogDomain B:=⟨Real.log_pos rb.1,mul_pos kp tr.1,mul_lt_mul_of_pos_left tr.2 kp⟩
  have valid:=every_actual_infinite_original_fixed_frame_spiral_has_one_true_analytic_minimal_log_height_and_its_cartesian_slope_is_read_from_the_physical_normal_throughout_its_whole_open_halfstrip s normal ap (zero_le_one.trans turn) eb.1.le (eb.2.trans (min_le_right _ _)) un F (fun u y=>⟨(field u y).1,(field u y).2.2.2.2.2.imp (fun lt=>lt.le.trans (by linarith only [eb.1])) (fun lt=>lt.le.trans (by linarith only [eb.1]))⟩) z openz
  have xF:X (F (r,t))=x:=(congrArg X mark).trans xp
  have supp:∃d>0,∀w∈s.image,inner ℝ w m=inner ℝ (X (F (r,t))) m→dist w (X (F (r,t)))<d→‖X (F (r,t))-inner ℝ (X (F (r,t))) m • m‖≤‖w-inner ℝ (X (F (r,t))) m • m‖:=by rw [xF,equal];exact ⟨δ,δp,support⟩
  have crit:=a_true_original_supporting_cylinder_at_an_interior_mark_of_an_infinite_polar_material_graph_forces_its_actual_canonical_angular_height_to_have_a_local_extremum_and_zero_angular_derivative s un ap F r t rb.1 tr (fun u y=>(field u y).1) supp
  refine ⟨valid.1,?_⟩
  simpa only [add_zero] using (crit.2.2 (by simpa only [add_zero] using valid.1.differentiableAt))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.nonfillability_of_the_original_surface_forces_arbitrarily_remote_genuine_angular_critical_marks_at_any_radial_and_angular_depth_of_ordered_infinite_original_spirals_in_its_fixed_plane
