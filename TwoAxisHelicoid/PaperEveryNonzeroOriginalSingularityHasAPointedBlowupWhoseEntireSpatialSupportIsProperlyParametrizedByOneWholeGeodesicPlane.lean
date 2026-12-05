import TwoAxisHelicoid.PaperAUniformLimitOfPhysicalExponentialMapsWithDivergingNormalRadiusAndBoundedIntrinsicCaptureParametrizesTheWholeSpatialTraceProperly
import TwoAxisHelicoid.PaperEveryPrescribedMaterialSequenceAtANonzeroSingularityHasACurvatureNormalizedPointedBlowupWithUniformLocalAreaAndShortPathsOnAllScales
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold Bundle MeasureTheory
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- Every prescribed original sample sequence at a genuine nonzero singularity yields, after
short material paths and curvature normalization, one global proper parametrization of its
entire pointed spatial limit. It is an actual locally uniform limit of physical exponential maps. -/
theorem every_original_material_sequence_approaching_a_nonzero_singularity_has_a_complete_pointed_spatial_trace_properly_parametrized_by_one_geodesic_plane
    (s:PaperSurface){a:ℕ→ℝ}(ap:∀i,0<a i)(shr:Tendsto a atTop (𝓝 0))(z:E3)(nz:z≠0)
    (sing:∀V∈𝓝 z,∀H:ℝ,∀ᶠ i in atTop,∃q:s.carrier,a i • coordinateToEuclidean (s.position q)∈V ∧
      H<surfaceCurvatureScale (fun p=>a i • s.position p) q)
    (p:ℕ→s.carrier)(hit:Tendsto (fun i=>a i • coordinateToEuclidean (s.position (p i))) atTop (𝓝 z)):
    let X:=coordinateToEuclidean ∘ s.position
    ∃(ι:ℕ→ℕ)(q:ℕ→s.carrier)(b:ℕ→ℝ),Tendsto ι atTop atTop ∧
      Tendsto (fun j=>a (ι j) • X (q j)) atTop (𝓝 z) ∧
      (∀j,HasShortPhysicalPath (fun v=>a (ι j) • X v) (p (ι j)) (q j) (1/((j:ℝ)+1))) ∧
      let Y:=fun j (v:s.carrier)=>b j • (s.position v-s.position (q j))
      let Z:=fun j (v:s.carrier)=>b j • (X v-X (q j))
      (∀j,0<b j ∧ surfaceCurvatureScale (Y j) (q j)=1) ∧
      (∀R>0,∀ᶠ j in atTop,∀v:s.carrier,‖Z j v‖<R → surfaceCurvatureScale (Y j) v≤2) ∧
      ∀l:Ultrafilter ℕ,(l:Filter ℕ)≤atTop→∃F:ℂ→E3,IsProperMap F ∧
        range F=materialSetTrace l (fun j=>range (Z j)) ∧ F 0=0 ∧
        TendstoLocallyUniformly (fun j=>s.pointedPhysicalExponential (q j) (b j)) F (l:Filter ℕ) ∧
        ∀R>0,∀u∈ball (0:ℂ) R,∀v∈ball (0:ℂ) R,dist (F u) (F v)≤Real.exp (2*R)*dist u v:=by
  intro X
  obtain ⟨ι,q,it,qz,paths,ct,unit,all⟩:=any_material_sequence_approaching_a_nonzero_singularity_has_one_pointed_curvature_blowup_with_uniform_area_and_intrinsic_capture_in_every_fixed_ball s ap shr z nz sing p hit
  let c:=fun j=>surfaceCurvatureScale (fun w=>a (ι j) • s.position w) (q j)
  let b:=fun j=>a (ι j)*c j
  refine ⟨ι,q,b,it,qz,paths,?_⟩
  intro Y Z
  have bp(j:ℕ):0<b j:=(unit j).1
  have cp(j:ℕ):0<c j:=pos_of_mul_pos_right (bp j) (ap _).le
  have eq(j:ℕ)(v:s.carrier):coordinateToEuclidean (Y j v)=Z j v:=by dsimp only [Y,Z,X,comp_apply];rw [map_smul,map_sub]
  have take(R:ℝ)(rp:0<R):∃C>0,∀ᶠ j in atTop,∀w:s.carrier,‖Z j w‖<R →
      HasShortPhysicalPath (Z j) (q j) w C ∧ surfaceCurvatureScale (Y j) w≤2:=by
    obtain ⟨C,up,ready⟩:=all R rp
    refine ⟨C,up,ready.mono ?_⟩
    intro j row w near
    have it':coordinateToEuclidean ∘ Y j=Z j:=funext (eq j)
    have pair:=row.2 w (show ‖(coordinateToEuclidean ∘ Y j) w‖<R by rw [it'];exact near)
    change HasShortPhysicalPath (coordinateToEuclidean ∘ Y j) (q j) w C ∧ surfaceCurvatureScale (Y j) w≤2 at pair
    rwa [it'] at pair
  have cur(R:ℝ)(rp:0<R):∀ᶠ j in atTop,∀w:s.carrier,‖Z j w‖<R→surfaceCurvatureScale (Y j) w≤2:=by
    obtain ⟨_,_,good⟩:=take R rp
    exact good.mono fun _ h w hw=>(h w hw).2
  refine ⟨unit,cur,?_⟩
  intro l finer
  obtain ⟨F,lim,origin,cont,lips⟩:=locally_uniform_limits_on_the_entire_plane_of_the_true_physical_exponential_maps_of_locally_curvature_controlled_blowups s l b bp q (fun R rp=>(cur R rp).filter_mono finer)
  obtain ⟨B,_,normal⟩:=every_original_ball_up_to_the_ambient_distance_from_the_fixed_genus_core_is_a_normal_intrinsic_ball s
  have charts(R:ℝ)(rp:0<R):∀ᶠ j in (l:Filter ℕ),IsNormalIntrinsicBall s.physicalInducedMetric (q j) (R/b j):=by
    have sm:Tendsto (fun j=>a (ι j)*B+R/c j) atTop (𝓝 0):=by
      simpa only [zero_mul,add_zero,comp_apply] using ((shr.comp it).mul_const B).add (tendsto_const_nhds.div_atTop (show Tendsto c atTop atTop from ct))
    have room:=sm.eventually_lt qz.norm (norm_pos_iff.mpr nz)
    apply Filter.Eventually.filter_mono finer (room.mono ?_)
    intro j far
    apply normal (q j) (R/b j) (div_pos rp (bp j))
    apply (mul_le_mul_iff_right₀ (ap (ι j))).mp
    change a (ι j)*B+R/c j<‖a (ι j) • X (q j)‖ at far
    rw [norm_smul,Real.norm_of_nonneg (ap _).le] at far
    rw [mul_add,show a (ι j)*(R/b j)=R/c j by dsimp only [b];field_simp [((ap (ι j)).ne'),(cp j).ne']]
    exact far.le
  have capture(T:ℝ)(tp:0<T):∃C>0,∀ᶠ j in (l:Filter ℕ),∀w:s.carrier,‖Z j w‖<T →
      riemannianEDistOf s.physicalInducedMetric (q j) w≤ENNReal.ofReal (C/b j):=by
    obtain ⟨C,cp,ok⟩:=take T tp
    refine ⟨C,cp,(ok.filter_mono finer).mono ?_⟩
    intro j good w near
    have scale(u v:s.carrier):dist (X u) (X v)=(b j)⁻¹*dist (Z j u) (Z j v):=by
      dsimp only [Z]
      rw [dist_smul₀,Real.norm_of_nonneg (bp j).le,dist_sub_right,←mul_assoc,inv_mul_cancel₀ (bp j).ne',one_mul]
    have path:=((good w near).1).of_dist_scale (inv_pos.mpr (bp j)) scale
    rw [←div_eq_inv_mul] at path
    exact the_full_induced_riemannian_distance_is_bounded_by_the_actual_speed_of_every_material_lipschitz_path s path
  obtain ⟨proper,support⟩:=global_physical_exponential_limits_are_proper_and_cover_every_point_of_the_entire_captured_spatial_trace s l b bp q F cont lim charts capture
  exact ⟨F,proper,support,origin,lim,lips⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_original_material_sequence_approaching_a_nonzero_singularity_has_a_complete_pointed_spatial_trace_properly_parametrized_by_one_geodesic_plane
