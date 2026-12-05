import TwoAxisHelicoid.PaperFullPlaneActuallySampledAtSingularPoints
import TwoAxisHelicoid.PaperEquatorNormalsDetermineFlatAtlas
import TwoAxisHelicoid.CurvatureScaleDilation
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace

/-- Material tests can include an arbitrary index-dependent predicate. A
convergent ratio of observation scales dilates their marked spatial limit. -/
theorem converging_ratios_of_physical_scales_transport_all_material_tests_on_the_same_filter
    {ι P : Type*} {l : Filter ι} {a b : ι → ℝ} (ap : ∀ i, 0 < a i)
    {k : ℝ} (ratio : Tendsto (fun i => b i/a i) l (𝓝 k)) (X : P → E3)
    (test : ι → P → Prop) {x : E3}
    (samples : ∀ V ∈ 𝓝 x, ∀ᶠ i in l, ∃ p:P, a i • X p ∈ V ∧ test i p) :
    ∀ W ∈ 𝓝 (k • x), ∀ᶠ i in l, ∃ p:P, b i • X p ∈ W ∧ test i p := by
  intro W nw
  have cv : Continuous (fun v:ℝ × E3 => v.1 • v.2) := continuous_fst.smul continuous_snd
  obtain ⟨U,hu,V,hv,rect⟩ := mem_nhds_prod_iff.mp (cv.continuousAt.preimage_mem_nhds (x:=(k,x)) nw)
  filter_upwards [ratio.eventually hu,samples V hv] with i ui ⟨p,yp,tp⟩
  have eq : (b i / a i) • (a i • X p) = b i • X p := by
    rw [smul_smul,div_mul_cancel₀ _ (ap i).ne']
  exact ⟨p,eq ▸ rect (show (b i / a i,a i • X p) ∈ U ×ˢ V from ⟨ui,yp⟩),tp⟩

/-- Actual curvature blow-up on the same original material persists at a
comparable moving scale, with precisely the dilated point as its location. -/
theorem converging_positive_ratios_of_original_dilations_transport_all_true_material_curvature_concentrations
    (s:PaperSurface) {ι:Type*} {l:Filter ι} {a b:ι→ℝ} (ap:∀i,0<a i) (bp:∀i,0<b i)
    {k:ℝ} (ratio:Tendsto (fun i=> b i/a i) l (𝓝 k)) {x:E3}
    (samples:∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in l,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      B<surfaceCurvatureScale (fun q=>a i • s.position q) p):
    ∀W∈𝓝 (k • x),∀B:ℝ,∀ᶠ i in l,∃p:s.carrier,b i • coordinateToEuclidean (s.position p)∈W ∧
      B<surfaceCurvatureScale (fun q=>b i • s.position q) p := by
  intro W nw B
  let T := max B 0 * (k+1)
  let X := coordinateToEuclidean ∘ s.position
  have moved := converging_ratios_of_physical_scales_transport_all_material_tests_on_the_same_filter ap ratio X
    (fun i p => T < surfaceCurvatureScale (fun q => a i • s.position q) p) (fun V hv => samples V hv T) W nw
  filter_upwards [moved,ratio.eventually_lt_const (lt_add_one k)] with i ⟨p,pw,high⟩ ub
  refine ⟨p,pw,?_⟩
  have sc (v:ℝ) (vp:0<v) : surfaceCurvatureScale (fun q=>v • s.position q) p = surfaceCurvatureScale s.position p/v := by
    simpa only [sub_zero] using positive_surface_dilation_curvature s.regular_charts s.minimal vp 0 p
  rw [sc _ (ap i)] at high
  rw [sc _ (bp i),lt_div_iff₀ (bp i)]
  have rate := div_pos (bp i) (ap i)
  have small : B * (b i/a i) ≤ T := (mul_le_mul_of_nonneg_right (le_max_left _ _) rate.le).trans (mul_le_mul_of_nonneg_left ub.le (le_max_right _ _))
  have pay := (lt_div_iff₀ (ap i)).mp (small.trans_lt high)
  rwa [mul_assoc,div_mul_cancel₀ _ (ap i).ne'] at pay

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.converging_ratios_of_physical_scales_transport_all_material_tests_on_the_same_filter
#print axioms TwoAxisHelicoid.Paper.converging_positive_ratios_of_original_dilations_transport_all_true_material_curvature_concentrations
