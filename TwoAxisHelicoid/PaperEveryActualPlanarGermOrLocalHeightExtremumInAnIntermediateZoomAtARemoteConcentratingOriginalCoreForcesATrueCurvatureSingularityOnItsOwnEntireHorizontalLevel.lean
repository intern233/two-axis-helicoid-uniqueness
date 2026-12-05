import TwoAxisHelicoid.PaperOneActualFlatGermOnAnEverywhereRegularPlaneOfAnyCenteredOriginalSequenceForcesGenuineTransverseMaterialSectionsAcrossArbitrarilyLargeProjectedDisks
import TwoAxisHelicoid.PaperAtEveryHorizontalLevelDisjointFromAllActualSecondaryCurvatureSingularitiesOneGenuineMaterialPlanarGermOrHeightExtremumGivesAWholePlaneOfTrueFlatLimitPatches
import TwoAxisHelicoid.PaperNoIntermediateZoomAtAnOffOriginMaterialCurvatureCoreAdmitsCompleteRegularPlanarSectionsAtAnyOffsetEvenWhenAllOtherSupportLiesOnOnlyOneSide

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology ContDiff

/-- At an intermediate zoom around a genuine concentrating original core, a
single planar limit germ forces an actual secondary curvature singularity
at precisely the same height. No angular, multiplicity or proper-leaf input
is needed. -/
theorem every_flat_germ_at_an_intermediate_zoom_of_a_true_off_origin_core_forces_some_secondary_curvature_concentration_at_its_exact_height
    (s:PaperSurface)(l:Ultrafilter ℕ)(finer:(l:Filter ℕ)≤atTop)(a t:ℕ→ℝ)
    (ap:∀i,0<a i)(tp:∀i,0<t i)(shr:Tendsto a (l:Filter ℕ) (𝓝 0))(small:Tendsto t (l:Filter ℕ) (𝓝 0))
    (q:ℕ→s.carrier){v:E3}(nz:v≠0):
    let X:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
    let o:=fun i=>X i (q i)
    let κ:=fun i=>surfaceCurvatureScale (fun w=>a i • s.position w)
    let b:=fun i=>a i/t i
    let S:=ActualSecondaryCurvatureConcentrations s a t o (l:Filter ℕ)
    Tendsto o (l:Filter ℕ) (𝓝 v)→Tendsto (fun i=>t i*κ i (q i)) (l:Filter ℕ) atTop →
    ∀{n:E3},‖n‖=1→∀{h:ℝ}{x:E3},inner ℝ n x=h→HasCenteredOriginalFlatGerm s q b l n h x→
      ∃z∈S,inner ℝ n z=h := by
  intro X o κ b S here blow n un h x xh germ
  by_contra no
  have free(y:E3)(yh:inner ℝ n y=h):y∉S:=fun ys=>no ⟨y,ys,yh⟩
  have origin:(0:E3)∈S:=by
    intro ε ep B
    filter_upwards [blow.eventually_gt_atTop B] with i high
    exact ⟨q i,by simp only [o,X,sub_self,smul_zero,dist_self];exact ep,high⟩
  have hn:h≠0:=by intro hz;exact free 0 (by rw [inner_zero_right,hz]) origin
  let Y:=fun i=>centeredCurvatureDilation s.position (q i) (b i)
  let Z:=fun i=>coordinateToEuclidean ∘ Y i
  let W:=fun i (p:s.carrier)=>(t i)⁻¹ • (X i p-o i)
  have bp(i:ℕ):0<b i:=div_pos (ap i) (tp i)
  have spatial(i:ℕ)(p:s.carrier):Z i p=W i p:=by
    dsimp only [Z,Y,Function.comp_apply,centeredCurvatureDilation,b,W,X,o]
    rw [map_smul,map_sub,←smul_sub,smul_smul,div_eq_inv_mul]
  have reg(y:E3)(yh:inner ℝ n y=h):∃R>0,∃B:ℝ,∀ᶠ i in (l:Filter ℕ),∀p:s.carrier,
      dist (Z i p) y<R→surfaceCurvatureScale (Y i) p≤B:=by
    obtain ⟨U,op,sub,B,_,cap⟩:=every_compact_subset_away_from_the_true_curvature_concentrations_of_an_arbitrary_secondary_zoom_has_a_single_open_neighborhood_with_a_uniform_original_material_curvature_bound s a t o l (isCompact_singleton (x:=y)) (fun z hz=>by rw [mem_singleton_iff.mp hz];exact free y yh)
    obtain ⟨R,rp,inside⟩:=Metric.isOpen_iff.mp op y (sub (mem_singleton y))
    refine ⟨R,rp,B,?_⟩
    filter_upwards [cap] with i cap
    intro p close
    have wnear:dist (W i p) y<R:=by rwa [←spatial]
    have bd:=cap p (inside (mem_ball.mpr wnear))
    change t i*surfaceCurvatureScale (fun w=>a i • s.position w) p≤B at bd
    rw [centeredCurvatureDilation_curvature s.regular_charts s.minimal (q i) p (bp i)]
    have ks:=positive_surface_dilation_curvature s.regular_charts s.minimal (ap i) 0 p
    simp only [sub_zero] at ks
    rw [ks] at bd
    convert bd using 1
    dsimp only [b];field_simp
  let T:=|h|+2
  have tpos:0<T:=by dsimp only [T];positivity
  obtain ⟨B,bpos,barrier⟩:=in_every_intermediate_zoom_at_an_off_origin_concentrating_core_one_fixed_projected_disk_excludes_all_genuine_regular_sections_with_center_in_a_prescribed_bounded_window s ap tp shr small q nz here blow T tpos
  let ε:=min 1 (|h|/2)
  have ep:0<ε:=lt_min zero_lt_one (half_pos (abs_pos.mpr hn))
  have sections:=one_planar_germ_on_an_entirely_regular_level_of_any_centered_original_sequence_yields_true_transverse_material_sections_on_all_large_disks s q b l finer bp un h reg xh germ B ε ep
  obtain ⟨i,excl,⟨F,law⟩⟩:=((barrier 0).and sections).exists
  let z₀:closedBall (0:ℂ) B:=⟨0,mem_closedBall_self bpos.le⟩
  let p:=F z₀
  let P:=concentrationPlaneProjection un
  have lo:|inner ℝ n (Z i p)-h|<ε:=(law z₀).2.1
  have norm:‖Z i p‖=|inner ℝ n (Z i p)|:=by
    have axis:=a_spatial_point_with_prescribed_projection_is_the_exact_normal_displacement_from_its_planar_foot un (Z i p) 0
      ((law z₀).1.trans (map_zero P).symm)
    rw [inner_zero_right,sub_zero,zero_add] at axis
    conv_lhs=>rw [axis,norm_smul,Real.norm_eq_abs,un,mul_one]
  have near:‖W i p‖<T:=by
    rw [←spatial,norm]
    have tri:|inner ℝ n (Z i p)|≤|inner ℝ n (Z i p)-h|+|h|:=by
      simpa only [sub_add_cancel] using abs_add_le (inner ℝ n (Z i p)-h) h
    dsimp only [T]
    linarith only [tri,lo,show ε≤1 from min_le_left _ _]
  have eqW:W i=Z i:=funext fun u=>(spatial i u).symm
  have bad:=excl P (concentrationPlaneProjection_properties un).2.2.1 F
    (fun z=>by change P (W i (F z))=z.val;rw [eqW];exact (law z).1)
    (fun z=>by change ∃V∈𝓝 (F z),InjOn (P ∘ W i) V;rw [eqW];exact (law z).2.2) z₀ rfl near
  have zero:Z i p=0:=(spatial i p).trans bad.1
  rw [zero,inner_zero_right,zero_sub,abs_neg] at lo
  linarith only [lo,show ε≤|h|/2 from min_le_right _ _,abs_pos.mpr hn]

theorem any_true_material_height_extremum_of_a_regular_translated_limit_disk_at_a_remote_concentrating_core_has_an_actual_secondary_singular_point_at_exactly_its_height
    (s:PaperSurface)(l:Ultrafilter ℕ)(finer:(l:Filter ℕ)≤atTop)(a t:ℕ→ℝ)
    (ap:∀i,0<a i)(tp:∀i,0<t i)(shr:Tendsto a (l:Filter ℕ) (𝓝 0))(small:Tendsto t (l:Filter ℕ) (𝓝 0))
    (q:ℕ→s.carrier){v:E3}(nz:v≠0):
    let X:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
    let o:=fun i=>X i (q i)
    let κ:=fun i=>surfaceCurvatureScale (fun w=>a i • s.position w)
    let b:=fun i=>a i/t i
    let S:=ActualSecondaryCurvatureConcentrations s a t o (l:Filter ℕ)
    Tendsto o (l:Filter ℕ) (𝓝 v)→Tendsto (fun i=>t i*κ i (q i)) (l:Filter ℕ) atTop →
    ∀{n:E3},‖n‖=1→∀Q:CenteredOriginalLimitDisk s q b l,∀u∈ball (0:ℂ) Q.radius,
      let H:=fun z=>inner ℝ n (coordinateToEuclidean (Q.position z))
      (IsLocalMin H u ∨ IsLocalMax H u)→∃z∈S,inner ℝ n z=H u := by
  intro X o κ b S here blow n un Q u inside H extremum
  exact every_flat_germ_at_an_intermediate_zoom_of_a_true_off_origin_core_forces_some_secondary_curvature_concentration_at_its_exact_height s l finer a t ap tp shr small q nz here blow un rfl
    (Q.a_local_height_extremum_gives_an_actual_planar_germ n inside extremum)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_flat_germ_at_an_intermediate_zoom_of_a_true_off_origin_core_forces_some_secondary_curvature_concentration_at_its_exact_height
#print axioms TwoAxisHelicoid.Paper.any_true_material_height_extremum_of_a_regular_translated_limit_disk_at_a_remote_concentrating_core_has_an_actual_secondary_singular_point_at_exactly_its_height
