import TwoAxisHelicoid.PaperAtEveryUnmarkedNonzeroSingularityUniformlyComparableOriginalCurvatureCoresOccurAtEveryPrescribedHeightInAllDirectionsAlongTheWholePointedSequence
import TwoAxisHelicoid.PaperEveryMaterialSheetInAnArbitraryFixedBlowupWindowHasUniformShortPaths
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold Bundle
open scoped Topology RealInnerProductSpace ContDiff Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
/-- A prescribed sequence of curvature-normalized material centers on expanding
controlled windows outside the genus core has properly embedded nonflat plane
limits. No reselection of centers, no marked lines, and no parent blowdown are needed. -/
theorem all_prescribed_pointed_unit_curvature_sequences_with_expanding_physical_control_far_from_the_genus_core_have_a_properly_embedded_entire_nonflat_limit
    (s:PaperSurface)(q:ℕ→s.carrier)(b:ℕ→ℝ)(bp:∀i,0<b i)
    (far:∀B J:ℝ,∀ᶠ i in atTop,b i*B+J<b i*‖coordinateToEuclidean (s.position (q i))‖)
    (unit:∀i,surfaceCurvatureScale (centeredCurvatureDilation s.position (q i) (b i)) (q i)=1)
    (bounded:∀R>0,∀ᶠ i in atTop,∀w:s.carrier,‖coordinateToEuclidean (centeredCurvatureDilation s.position (q i) (b i) w)‖<R →
      surfaceCurvatureScale (centeredCurvatureDilation s.position (q i) (b i)) w≤2)
    (l:Ultrafilter ℕ)(finer:(l:Filter ℕ)≤atTop):
    ∃F:ℂ→E3,Nonempty (CenteredOriginalPlaneCharts s q b l F) ∧ IsProperMap F ∧ Topology.IsClosedEmbedding F ∧
      range F=materialSetTrace l (fun i=>range (coordinateToEuclidean ∘ centeredCurvatureDilation s.position (q i) (b i))) ∧
      F 0=0 ∧ TendstoLocallyUniformly (fun i=>s.pointedPhysicalExponential (q i) (b i)) F (l:Filter ℕ) ∧
      ∀m:E3,‖m‖=1→∀r>0,∃u:ℂ,‖F u‖<r ∧ 0 < inner ℝ (F u) m:=by
  let X:=coordinateToEuclidean ∘ s.position
  let Y:=fun i=>centeredCurvatureDilation s.position (q i) (b i)
  let Z:=fun i (w:s.carrier)=>b i • (X w-X (q i))
  have eq(i:ℕ)(w:s.carrier):coordinateToEuclidean (Y i w)=Z i w:=by simp only [Y,Z,X,centeredCurvatureDilation,map_smul,map_sub,comp_apply]
  have scale(i:ℕ)(w:s.carrier):surfaceCurvatureScale (fun t=>b i • s.position t) w=surfaceCurvatureScale (Y i) w:=by
    have c:=positive_surface_dilation_curvature s.regular_charts s.minimal (bp i) (s.position (q i)) w
    exact (by simpa only [sub_zero] using positive_surface_dilation_curvature s.regular_charts s.minimal (bp i) 0 w : surfaceCurvatureScale (fun t=>b i • s.position t) w=surfaceCurvatureScale s.position w/b i).trans c.symm
  have cur(R:ℝ)(rp:0<R):∀ᶠ i in atTop,∀w:s.carrier,‖Z i w‖<R→surfaceCurvatureScale (Y i) w≤2:=by
    filter_upwards [bounded R rp] with i h w hw;exact h w ((eq i w).symm ▸ hw)
  obtain ⟨F,lim,zero,cont,_⟩:=locally_uniform_limits_on_the_entire_plane_of_the_true_physical_exponential_maps_of_locally_curvature_controlled_blowups s l b bp q (fun R rp=>(cur R rp).filter_mono finer)
  obtain ⟨B,_,chart⟩:=every_original_ball_up_to_the_ambient_distance_from_the_fixed_genus_core_is_a_normal_intrinsic_ball s
  have charts(R:ℝ)(rp:0<R):∀ᶠ i in (l:Filter ℕ),IsNormalIntrinsicBall s.physicalInducedMetric (q i) (R/b i):=by
    filter_upwards [(far B R).filter_mono finer] with i room
    apply chart _ _ (div_pos rp (bp i))
    apply (mul_le_mul_iff_right₀ (bp i)).mp
    rw [mul_add,mul_div_cancel₀ R (bp i).ne'];exact room.le
  have capture(T:ℝ)(tp:0<T):∃C>0,∀ᶠ i in (l:Filter ℕ),∀w:s.carrier,‖Z i w‖<T→
      riemannianEDistOf s.physicalInducedMetric (q i) w≤ENNReal.ofReal (C/b i):=by
    obtain ⟨C,J,cp,_,build⟩:=all_original_samples_in_any_fixed_normalized_curvature_window_have_uniform_short_paths T tp
    obtain ⟨D,_,get⟩:=build s
    refine ⟨C,cp,?_⟩
    filter_upwards [(far D J).filter_mono finer,(cur (C+2) (by linarith)).filter_mono finer] with i room bound w near
    let W:=fun t:s.carrier=>b i • X t
    have chord(v:s.carrier):dist (W v) (W (q i))=‖Z i v‖:=by simp only [W,Z,dist_eq_norm,smul_sub]
    have route:=get (b i) (bp i) (q i) (by simpa only [X,norm_smul,Real.norm_of_nonneg (bp i).le,comp_apply] using room.le)
      (by rw [scale,unit]) (fun v h=>by rw [scale];apply bound;rw [←chord];exact h.dist_le.trans_lt (by linarith)) w (by rw [←chord] at near;exact near)
    have ds(v t:s.carrier):dist (X v) (X t)=(b i)⁻¹*dist (W v) (W t):=by
      dsimp only [W];rw [dist_smul₀,Real.norm_of_nonneg (bp i).le,←mul_assoc,inv_mul_cancel₀ (bp i).ne',one_mul]
    have path:=route.1.of_dist_scale (inv_pos.mpr (bp i)) ds
    rw [←div_eq_inv_mul] at path
    exact the_full_induced_riemannian_distance_is_bounded_by_the_actual_speed_of_every_material_lipschitz_path s path
  obtain ⟨pr,support⟩:=global_physical_exponential_limits_are_proper_and_cover_every_point_of_the_entire_captured_spatial_trace s l b bp q F cont lim charts capture
  obtain ⟨A⟩:=true_pointed_minimal_charts_cover_the_geodesic_plane_limit_of_any_spatially_curvature_controlled_sequence_with_exhausting_normal_balls s l q b bp F cont lim charts (fun R rp=>(cur R rp).filter_mono finer)
  have functions(i:ℕ):coordinateToEuclidean ∘ centeredCurvatureDilation s.position (q i) (b i)=Z i:=funext (eq i)
  have same:range F=materialSetTrace l (fun i=>range (coordinateToEuclidean ∘ centeredCurvatureDilation s.position (q i) (b i))):=by simp only [functions];exact support
  refine ⟨F,⟨A⟩,pr,A.closed_embedding_of_entire_geodesic_plane bp pr,same,zero,lim,?_⟩
  intro m un r rp
  have bd:∀ᶠ i in (l:Filter ℕ),∀w:s.carrier,‖coordinateToEuclidean (Y i w)‖≤1 → surfaceCurvatureScale (Y i) w≤2:=
    ((bounded 2 (by norm_num)).filter_mono finer).mono fun i h w hw=>h w (hw.trans_lt (by norm_num))
  obtain ⟨y,hy,win,side⟩:=the_full_trace_of_a_pointed_unit_curvature_original_blowup_crosses_every_oriented_plane_at_the_center_in_each_window s l q b bp unit bd m un r rp
  obtain ⟨v,rfl⟩:=(show y∈range F from same.symm ▸ hy)
  exact ⟨v,win,side⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.all_prescribed_pointed_unit_curvature_sequences_with_expanding_physical_control_far_from_the_genus_core_have_a_properly_embedded_entire_nonflat_limit
