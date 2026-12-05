import TwoAxisHelicoid.PaperRawEndLimit
import TwoAxisHelicoid.PaperAllLocalMaterialExclusionsAndUniformCurvatureBoundsOnTheOriginalUnmarkedSurfaceTransportToAComparableMovingDilationOnTheSameOrdinarySequence
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace

/-- Change the observation magnitude by any positive factor with a finite
nonzero limit. The material indices and ultrafilter are unchanged. Both
spatial support and curvature concentrations are exactly rescaled. -/
theorem RawEndLimit.at_every_comparably_moving_ordinary_scale_there_is_a_true_synchronized_raw_blowdown_with_exact_physical_support_and_concentration_set
    {s:PaperSurface} {a b:ℕ→ℝ} (D:RawEndLimit s a) (bp:∀i,0<b i) {k:ℝ} (kp:0<k)
    (ratio:Tendsto (fun i=>b i/a i) atTop (𝓝 k)):
    ∃ E:RawEndLimit s b, E.l=D.l ∧ E.P=(fun x:E3=>k⁻¹ • x) ⁻¹' D.P ∧ E.L=(fun x:E3=>k⁻¹ • x) ⁻¹' D.L := by
  let P := (fun x:E3=>k⁻¹ • x) ⁻¹' D.P
  let L := (fun x:E3=>k⁻¹ • x) ⁻¹' D.L
  let X := coordinateToEuclidean ∘ s.position
  have sh:Tendsto b atTop (𝓝 0) := by
    simpa only [div_mul_cancel₀ _ (D.atlas.positive _).ne',mul_zero] using ratio.mul D.shrinks
  have inv (x:E3) : k • (k⁻¹ • x)=x := by rw [smul_smul,mul_inv_cancel₀ kp.ne',one_smul]
  have continuousInv : Continuous (fun x:E3 => k⁻¹ • x) := by fun_prop
  have prv:IsClosed P := D.pClosed.preimage continuousInv
  have lrv:IsClosed L := D.lClosed.preimage continuousInv
  have concentration (x:E3) (hx:x∈P) :
      ∀U∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃q:s.carrier,b i • X q∈U ∧ B<surfaceCurvatureScale (fun w=>b i • s.position w) q := by
    have prop := converging_positive_ratios_of_original_dilations_transport_all_true_material_curvature_concentrations s D.atlas.positive bp ratio (D.singular (k⁻¹ • x) hx)
    rwa [inv] at prop
  have regular (x:E3) (hx:x∉P) : ∃U∈𝓝 x,∃C:ℝ,∀ᶠ i in atTop,∀q:s.carrier,b i • X q∈U →
      surfaceCurvatureScale (fun w=>b i • s.position w) q≤C := by
    have prop := a_uniform_original_curvature_bound_near_a_regular_point_gives_a_uniform_bound_on_a_neighborhood_of_its_exact_image_at_the_new_comparable_scale s D.atlas.positive bp kp ratio (D.regular (k⁻¹ • x) hx)
    rwa [inv] at prop
  have hits (x:E3) (hx:x∈L) : ∀U∈𝓝 x,∀ᶠ i in atTop,∃q:s.carrier,b i • X q∈U := by
    have prop := converging_ratios_of_physical_scales_transport_all_material_tests_on_the_same_filter D.atlas.positive ratio X (fun _ _=>True)
      (x:=k⁻¹ • x) (fun V hv => (D.hits _ hx V hv).mono (fun i ⟨p,hp⟩ => ⟨p,hp,True.intro⟩))
    simpa only [inv,and_true] using prop
  have off (x:E3) (hx:x∉L) : ∃U∈𝓝 x,∀ᶠ i in atTop,∀q:s.carrier,b i • X q∉U := by
    obtain ⟨V,nv,avoid⟩ := D.outside (k⁻¹ • x) hx
    have prop := all_local_original_material_bounds_transport_to_a_comparable_moving_scale bp kp ratio X (fun _ _ => False) nv avoid
    rwa [inv] at prop
  let B : BlowdownRegularAtlas s b D.l P L := ⟨bp,prv,lrv,fun x hx => Classical.choice
    (paper_regular_spatial_limit_actual_patch s D.l D.finer b bp regular hits off hx)⟩
  have dim := (raw_blowdown_singular_projection_cover s b sh D.finer B concentration regular hits off).1
  have zero : (0:E3)∈P := by simpa only [P,mem_preimage,smul_zero] using D.origin
  let E : RawEndLimit s b := ⟨sh,P,L,D.l,B,D.finer,zero,prv,lrv,fun _ hx => D.inside hx,dim,concentration,regular,hits,off⟩
  exact ⟨E,rfl,rfl,rfl⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.RawEndLimit.at_every_comparably_moving_ordinary_scale_there_is_a_true_synchronized_raw_blowdown_with_exact_physical_support_and_concentration_set
