import TwoAxisHelicoid.PaperOpenPlaneConformalGeodesic
import TwoAxisHelicoid.PaperPushedPhysicalGeodesic
import TwoAxisHelicoid.PaperPhysicalChartInverseFamily

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Manifold Bundle Topology DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open scoped Topology Manifold ContDiff RealInnerProductSpace
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- A single ambient vector field encodes all intrinsic geodesics near the
center of a normally thickened conformal coordinate chart. -/
theorem conformal_chart_controls_nearby_physical_geodesics (U : TopologicalSpace.Opens ℂ)
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) U) (X : U→H) (F : ℂ→U) (W : ℂ→H) (s : ℂ→ℝ) (n : H)
    (G : H→ℂ × ℝ) {V : Set ℂ} (vo : IsOpen V) (zero : 0∈V)
    (sw : ContDiffOn ℝ ∞ W V) (swf : ∀ z, W z=X (F z))
    (sm : ContDiffOn ℝ ∞ s V) (pos : ∀ z∈V, 0<s z)
    (loc : ∀ z∈V, IsLocalDiffeomorphAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F z)
    (form : ∀ z∈V, ∀ u v : ℂ, pullbackMetricCoefficients g F z u v = s z * inner ℝ u v)
    (sg : ContDiffAt ℝ ∞ G (W 0))
    (left : G ∘ (fun q : ℂ × ℝ => W q.1 + q.2 • n) =ᶠ[𝓝 0] id) :
    let f := fun q : ℂ × ℝ => W q.1 + q.2 • n
    ∀ᶠ y in 𝓝 (F 0 : ℂ), ∀ (γ : ℝ→U) (t : ℝ), (γ t : ℂ)=y →
      ContDiffAt ℝ ∞ (fun a => (γ a : ℂ)) t → HasGeodesicEquationAt g γ t →
      HasDerivAt (curvePhase (X ∘ γ)) (pushedPhaseField f G (thickChartSpray s) (curvePhase (X ∘ γ) t)) t := by
  let f := fun q : ℂ × ℝ => W q.1 + q.2 • n
  obtain ⟨k,O,oo,om,kz,sk,into,rght,odes⟩ := plane_geodesics_in_conformal_chart U g F s vo zero sm pos loc form
  have sk0 := sk.contDiffAt (oo.mem_nhds om)
  have ct : Tendsto (chartZeroSection ∘ k) (𝓝 (F 0 : ℂ)) (𝓝 0) := by
    have h : Continuous chartZeroSection := continuous_id.prodMk continuous_const
    have c := (h.continuousAt.comp sk0.continuousAt).tendsto
    simpa only [comp_apply,kz, show chartZeroSection 0=0 from rfl] using c
  have wf : ContinuousAt f 0 := by
    have cs : ContinuousAt (fun q : ℂ × ℝ => W q.1) 0 :=
      ContinuousAt.comp (f := (Prod.fst : ℂ × ℝ→ℂ)) (sw.contDiffAt (vo.mem_nhds zero)).continuousAt continuousAt_fst
    exact cs.add (continuousAt_snd.smul continuousAt_const)
  have eq0 : f 0 = W 0 := by simp [f]
  have gc := ((sg.of_le (show (1:ℕ∞ω)≤∞ by simp)).eventually (by simp))
  have fct : Tendsto (f ∘ (chartZeroSection ∘ k)) (𝓝 (F 0 : ℂ)) (𝓝 (W 0)) := by
    rw [← eq0]
    exact wf.tendsto.comp ct
  filter_upwards [oo.mem_nhds om,ct.eventually left.eventuallyEq_nhds,fct.eventually gc] with y hy inv gs
  intro γ t yt sb geo
  let β := fun u : ℝ => (γ u : ℂ)
  let α := k ∘ β
  have ht : β t∈O := by change (γ t : ℂ)∈O; rwa [yt]
  have sa := (sk.contDiffAt (oo.mem_nhds ht)).comp t sb
  have st : ContDiffAt ℝ ∞ (chartZeroSection ∘ α) t :=
    (contDiff_id.prodMk (contDiff_const (c:=(0:ℝ)))).contDiffAt.comp t sa
  have oe := zero_section_conformal_spray sa (pos _ (into ht)) (odes γ t ht sb geo)
  have same : (X ∘ γ) =ᶠ[𝓝 t] f ∘ (chartZeroSection ∘ α) := by
    filter_upwards [sb.continuousAt.tendsto.eventually (oo.mem_nhds ht)] with u hu
    have val : F (k (γ u))=γ u := Subtype.ext (rght _ hu)
    change X (γ u) = W (k (γ u)) + (0:ℝ) • n
    rw [zero_smul,add_zero,swf,val]
  have hf : ContDiffAt ℝ ∞ f (chartZeroSection (α t)) :=
    ((sw.contDiffAt (vo.mem_nhds (into ht))).comp (chartZeroSection (α t)) contDiffAt_fst).add
      (contDiffAt_snd.smul contDiffAt_const)
  apply pushed_field_ordinary_curve f G (thickChartSpray s) (chartZeroSection ∘ α) (X ∘ γ) (t:=t) hf _ st same _ oe
  · rw [same.eq_of_nhds]
    change ContDiffAt ℝ 1 G (f (chartZeroSection (k (γ t))))
    rw [yt]
    exact gs
  · change G ∘ f =ᶠ[𝓝 (chartZeroSection (k (γ t)))] id
    rw [yt]
    exact inv

#print axioms conformal_chart_controls_nearby_physical_geodesics
end TwoAxisHelicoid.Paper

