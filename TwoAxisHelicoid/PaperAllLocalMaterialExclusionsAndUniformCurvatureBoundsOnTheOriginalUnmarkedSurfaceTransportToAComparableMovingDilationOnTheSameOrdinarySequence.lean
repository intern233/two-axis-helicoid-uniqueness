import TwoAxisHelicoid.PaperOnACommonFilterConvergingRatiosOfGenuineOriginalDilationsTransportEveryPhysicalMaterialWitnessAndEveryTrueCurvatureConcentrationWithTheExactChangeOfSpatialScale
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace

/-- An original uniform material test on an open spatial window remains valid
in a neighborhood of the dilated point at the second varying scale. -/
theorem all_local_original_material_bounds_transport_to_a_comparable_moving_scale
    {ι P:Type*} {l:Filter ι} {a b:ι→ℝ} (bp:∀i,0<b i)
    {k:ℝ} (kp:0<k) (ratio:Tendsto (fun i=>b i/a i) l (𝓝 k)) (X:P→E3)
    (test:ι→P→Prop) {x:E3} {V:Set E3} (v:V∈𝓝 x)
    (bound:∀ᶠ i in l,∀p:P,a i • X p∈V→test i p):
    ∃W∈𝓝 (k • x),∀ᶠ i in l,∀p:P,b i • X p∈W→test i p := by
  have inv : Tendsto (fun i=>a i/b i) l (𝓝 k⁻¹) := by
    simpa only [inv_div] using ratio.inv₀ kp.ne'
  have center : k⁻¹ • (k • x)=x := by rw [smul_smul,inv_mul_cancel₀ kp.ne',one_smul]
  have cv : Continuous (fun v:ℝ × E3 => v.1 • v.2) := continuous_fst.smul continuous_snd
  obtain ⟨U,hu,W,hw,rect⟩ := mem_nhds_prod_iff.mp (cv.continuousAt.preimage_mem_nhds (x:=(k⁻¹,k • x)) (center.symm ▸ v))
  refine ⟨W,hw,?_⟩
  filter_upwards [inv.eventually hu,bound] with i near all p placed
  apply all p
  have h := rect (show (a i/b i,b i • X p)∈U ×ˢ W from ⟨near,placed⟩)
  change (a i/b i) • (b i • X p) ∈ V at h
  rwa [smul_smul,div_mul_cancel₀ _ (bp i).ne'] at h

theorem a_uniform_original_curvature_bound_near_a_regular_point_gives_a_uniform_bound_on_a_neighborhood_of_its_exact_image_at_the_new_comparable_scale
    (s:PaperSurface) {ι:Type*} {l:Filter ι} {a b:ι→ℝ} (ap:∀i,0<a i) (bp:∀i,0<b i)
    {k:ℝ} (kp:0<k) (ratio:Tendsto (fun i=>b i/a i) l (𝓝 k)) {x:E3}
    (regular:∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in l,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V→
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B):
    ∃W∈𝓝 (k • x),∃C:ℝ,∀ᶠ i in l,∀p:s.carrier,b i • coordinateToEuclidean (s.position p)∈W→
      surfaceCurvatureScale (fun q=>b i • s.position q) p≤C := by
  obtain ⟨V,nv,B,cap⟩ := regular
  obtain ⟨W,nw,pay⟩ := all_local_original_material_bounds_transport_to_a_comparable_moving_scale bp kp ratio (coordinateToEuclidean ∘ s.position)
    (fun i p => surfaceCurvatureScale (fun q=>a i • s.position q) p≤B) nv cap
  have inv : Tendsto (fun i=>a i/b i) l (𝓝 k⁻¹) := by simpa only [inv_div] using ratio.inv₀ kp.ne'
  refine ⟨W,nw,max B 0 * (k⁻¹+1),?_⟩
  filter_upwards [pay,inv.eventually_lt_const (lt_add_one k⁻¹)] with i hi up p close
  have sc (v:ℝ) (vp:0<v) : surfaceCurvatureScale (fun q=>v • s.position q) p = surfaceCurvatureScale s.position p/v := by
    simpa only [sub_zero] using positive_surface_dilation_curvature s.regular_charts s.minimal vp 0 p
  have bd := hi p close
  rw [sc _ (ap i)] at bd
  rw [sc _ (bp i)]
  calc
    _ = (surfaceCurvatureScale s.position p / a i) * (a i / b i) := by field_simp [(ap i).ne', (bp i).ne']
    _ ≤ max B 0 * (k⁻¹ + 1) := mul_le_mul (bd.trans (le_max_left _ _)) up.le (div_pos (ap i) (bp i)).le (le_max_right _ _)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.all_local_original_material_bounds_transport_to_a_comparable_moving_scale
#print axioms TwoAxisHelicoid.Paper.a_uniform_original_curvature_bound_near_a_regular_point_gives_a_uniform_bound_on_a_neighborhood_of_its_exact_image_at_the_new_comparable_scale
