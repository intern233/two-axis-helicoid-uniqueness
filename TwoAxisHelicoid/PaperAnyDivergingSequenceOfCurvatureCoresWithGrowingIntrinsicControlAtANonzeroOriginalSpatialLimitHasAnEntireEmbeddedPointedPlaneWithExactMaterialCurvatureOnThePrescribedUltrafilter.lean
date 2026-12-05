import TwoAxisHelicoid.PaperALargeSignedHeightCurvatureProductOnTheActualPointedPlaneProducesAnOriginalSuccessorAboveThatHeightWithPrescribedOwnScaleControlAndAnExplicitMaterialPathBudget
import TwoAxisHelicoid.PaperAllSheetsInAnyMultipleOfTheSelectedOriginalCurvatureLengthAdmitShortPaths
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace Manifold Bundle
open scoped Topology RealInnerProductSpace ContDiff Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- Arbitrary prescribed diverging curvature cores with growing intrinsic control
already have an entire embedded pointed limit on the very same original ultrafilter.
Every convergent material sequence carries its exact limiting principal curvature. -/
theorem any_prescribed_diverging_sequence_of_curvature_cores_with_growing_intrinsic_control_has_a_true_embedded_pointed_plane_with_exact_principal_curvature_on_its_original_filter
    (s:PaperSurface)(l:Ultrafilter ℕ){a c:ℕ→ℝ}(ap:∀i,0<a i)(cp:∀i,0<c i)
    (shr:Tendsto a (l:Filter ℕ) (𝓝 0))(grow:Tendsto c (l:Filter ℕ) atTop)
    (q:ℕ→s.carrier){z:E3}(nz:z≠0):
    let X:=coordinateToEuclidean ∘ s.position
    let W:=fun i (w:s.carrier)=>a i • X w
    let κ:=fun i=>surfaceCurvatureScale (fun w=>a i • s.position w)
    Tendsto (fun i=>W i (q i)) (l:Filter ℕ) (𝓝 z) →
    (∀ᶠ i in (l:Filter ℕ),κ i (q i)=c i) →
    (∀K>0,∀ᶠ i in (l:Filter ℕ),∀w:s.carrier,HasShortPhysicalPath (W i) (q i) w (K/c i)→κ i w≤2*c i) →
    let b:=fun i=>a i*c i
    let Z:=fun i (w:s.carrier)=>b i • (X w-X (q i))
    let μ:=fun i=>surfaceCurvatureScale (fun w=>b i • s.position w)
    (∀T>0,∀ᶠ i in (l:Filter ℕ),∀w:s.carrier,‖Z i w‖<T→μ i w≤2) ∧
    ∃(F:ℂ→E3)(A:CenteredOriginalPlaneCharts s q b l F),Topology.IsClosedEmbedding F ∧
      range F=materialSetTrace l (fun i=>range (Z i)) ∧ F 0=0 ∧
      TendstoLocallyUniformly (fun i=>s.pointedPhysicalExponential (q i) (b i)) F (l:Filter ℕ) ∧
      chartCurvatureScale (A.disk 0).position 0=1 ∧ ∀(u:ℂ)(v:ℕ→s.carrier),
        Tendsto (fun i=>Z i (v i)) (l:Filter ℕ) (𝓝 (F u)) →
          Tendsto (fun i=>μ i (v i)) (l:Filter ℕ) (𝓝 (chartCurvatureScale (A.disk u).position 0)):=by
  intro X W κ location base control b Z μ
  have bp(i:ℕ):0<b i:=mul_pos (ap i) (cp i)
  have cur(i:ℕ)(w:s.carrier):μ i w=κ i w/c i:=by
    have h:=positive_surface_dilation_curvature s.regular_charts s.minimal (bp i) 0 w
    have h':=positive_surface_dilation_curvature s.regular_charts s.minimal (ap i) 0 w
    simp only [sub_zero] at h h'
    change surfaceCurvatureScale (fun v=>b i • s.position v) w=surfaceCurvatureScale (fun v=>a i • s.position v) w/c i
    rw [h,h',div_div]
  have tr(i:ℕ)(w:s.carrier):surfaceCurvatureScale (fun v=>b i • (s.position v-s.position (q i))) w=μ i w:=by
    rw [positive_surface_dilation_curvature s.regular_charts s.minimal (bp i) (s.position (q i))]
    symm;simpa only [sub_zero] using positive_surface_dilation_curvature s.regular_charts s.minimal (bp i) 0 w
  have distEq(i:ℕ)(u v:s.carrier):dist (Z i u) (Z i v)=c i*dist (W i u) (W i v):=by
    simp only [Z,W,dist_smul₀,Real.norm_of_nonneg (ap i).le,Real.norm_of_nonneg (bp i).le,dist_sub_right,b]
    ring
  have center(i:ℕ):Z i (q i)=0:=by simp only [Z,sub_self,smul_zero]
  have room(B J:ℝ):∀ᶠ i in (l:Filter ℕ),a i*B+J/c i≤‖W i (q i)‖:=by
    have small:Tendsto (fun i=>a i*B+J/c i) (l:Filter ℕ) (𝓝 0):=by simpa only [zero_mul,add_zero] using (shr.mul_const B).add (tendsto_const_nhds.div_atTop grow)
    exact (small.eventually_lt location.norm (norm_pos_iff.mpr nz)).mono fun _ h=>h.le
  have access(T:ℝ)(tp:0<T):∃C>0,∀ᶠ i in (l:Filter ℕ),∀w:s.carrier,‖Z i w‖<T →
      HasShortPhysicalPath (W i) (q i) w (C/c i) ∧ μ i w≤2:=by
    obtain ⟨C,J,scp,_,build⟩:=all_original_sheets_in_any_multiple_of_a_controlled_curvature_length_have_short_paths T tp
    obtain ⟨B,_,use⟩:=build s
    refine ⟨C,scp,?_⟩
    filter_upwards [room B J,base,control (C+1) (by positivity)] with i far same cap w inside
    have norm:‖Z i w‖=c i*dist (W i w) (W i (q i)):=by rw [←distEq,center,dist_zero_right]
    have near:dist (W i w) (W i (q i))<T/c i:=(lt_div_iff₀ (cp i)).mpr (by rwa [mul_comm,←norm])
    have h:=use (a i) (ap i) (q i)
    change 0<κ i (q i)→a i*B+J/κ i (q i)≤‖W i (q i)‖→(∀y,HasShortPhysicalPath (W i) (q i) y ((C+1)/κ i (q i))→κ i y≤2*κ i (q i))→∀y,dist (W i y) (W i (q i))<T/κ i (q i)→HasShortPhysicalPath (W i) (q i) y (C/κ i (q i)) ∧ κ i y≤2*κ i (q i) at h
    rw [same] at h
    obtain ⟨path,bd⟩:=h (cp i) far cap w near
    exact ⟨path,(cur i w) ▸ (div_le_iff₀ (cp i)).mpr bd⟩
  have cap(T:ℝ)(tp:0<T):∀ᶠ i in (l:Filter ℕ),∀w:s.carrier,‖Z i w‖<T→μ i w≤2:=by
    obtain ⟨_,_,ok⟩:=access T tp
    exact ok.mono fun i h w hw=>(h w hw).2
  have cap'(T:ℝ)(tp:0<T):∀ᶠ i in (l:Filter ℕ),∀w:s.carrier,‖Z i w‖<T→surfaceCurvatureScale (fun v=>b i • (s.position v-s.position (q i))) w≤2:=(cap T tp).mono fun i h w hw=>(tr i w).symm ▸ h w hw
  obtain ⟨F,lim,f0,cont,_⟩:=locally_uniform_limits_on_the_entire_plane_of_the_true_physical_exponential_maps_of_locally_curvature_controlled_blowups s l b bp q cap'
  obtain ⟨B,_,normal⟩:=every_original_ball_up_to_the_ambient_distance_from_the_fixed_genus_core_is_a_normal_intrinsic_ball s
  have charts(R:ℝ)(rp:0<R):∀ᶠ i in (l:Filter ℕ),IsNormalIntrinsicBall s.physicalInducedMetric (q i) (R/b i):=by
    filter_upwards [room B R] with i far
    apply normal _ _ (div_pos rp (bp i))
    apply (mul_le_mul_iff_right₀ (ap i)).mp
    change a i*B+R/c i≤‖a i • X (q i)‖ at far
    rwa [norm_smul,Real.norm_of_nonneg (ap i).le,←show a i*(R/b i)=R/c i by dsimp only [b];field_simp [(ap i).ne',(cp i).ne'],←mul_add] at far
  have capture(T:ℝ)(tp:0<T):∃C>0,∀ᶠ i in (l:Filter ℕ),∀w:s.carrier,‖Z i w‖<T→ riemannianEDistOf s.physicalInducedMetric (q i) w≤ENNReal.ofReal (C/b i):=by
    obtain ⟨C,scp,ok⟩:=access T tp
    refine ⟨C,scp,ok.mono ?_⟩
    intro i good w hw
    have scale(v x:s.carrier):dist (X v) (X x)=(a i)⁻¹*dist (W i v) (W i x):=by simp only [W,dist_smul₀,Real.norm_of_nonneg (ap i).le,←mul_assoc,inv_mul_cancel₀ (ap i).ne',one_mul]
    have path:=((good w hw).1).of_dist_scale (inv_pos.mpr (ap i)) scale
    rw [show (a i)⁻¹*(C/c i)=C/b i by dsimp only [b];ring] at path
    exact the_full_induced_riemannian_distance_is_bounded_by_the_actual_speed_of_every_material_lipschitz_path s path
  obtain ⟨proper,trace⟩:=global_physical_exponential_limits_are_proper_and_cover_every_point_of_the_entire_captured_spatial_trace s l b bp q F cont lim charts capture
  obtain ⟨A⟩:=true_pointed_minimal_charts_cover_the_geodesic_plane_limit_of_any_spatially_curvature_controlled_sequence_with_exhausting_normal_balls s l q b bp F cont lim charts cap'
  have emb:=A.closed_embedding_of_entire_geodesic_plane bp proper
  have exactκ:=A.principal_curvature_of_every_approaching_original_material_sequence_converges_to_the_actual_curvature_of_the_same_pointed_plane bp emb.isEmbedding trace cap
  have unit:Tendsto (fun i=>μ i (q i)) (l:Filter ℕ) (𝓝 (1:ℝ)):=tendsto_const_nhds.congr' (base.mono fun i h=>by change 1=μ i (q i);rw [cur,h,div_self (cp i).ne'])
  have at0:Tendsto (fun i=>Z i (q i)) (l:Filter ℕ) (𝓝 (F 0)):=f0.symm ▸ tendsto_const_nhds.congr (fun i=>(center i).symm)
  exact ⟨cap,F,A,emb,trace,f0,lim,tendsto_nhds_unique (exactκ 0 q at0) unit,exactκ⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.any_prescribed_diverging_sequence_of_curvature_cores_with_growing_intrinsic_control_has_a_true_embedded_pointed_plane_with_exact_principal_curvature_on_its_original_filter

