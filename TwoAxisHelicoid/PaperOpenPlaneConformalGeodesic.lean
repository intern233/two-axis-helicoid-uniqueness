import TwoAxisHelicoid.PaperConformalChartSprayJets
import TwoAxisHelicoid.PaperGeodesicPhaseTransition
import TwoAxisHelicoid.Vendor.Plateau.Topology.Manifold.LocalDiffeomorph.Open
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Metric.Pullback.Chart

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Manifold Bundle Topology DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open scoped Topology Manifold ContDiff RealInnerProductSpace
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace
private local instance : ContinuousDualEquiv ℂ := IsCoercive.continuousDualEquivOfFiniteDimensional
private local instance : NormedAddCommGroup (ℂ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (ℂ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup SprayPlaneForm := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ SprayPlaneForm := ContinuousLinearMap.toNormedSpace

/-- A genuine conformal immersion chart has a single local inverse usable by
every geodesic through the corresponding open neighborhood. Its ordinary
position and velocity satisfy the spray of its actual pullback metric. -/
theorem plane_geodesics_in_conformal_chart (U : TopologicalSpace.Opens ℂ) (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) U)
    (F : ℂ→U) (s : ℂ→ℝ) {V : Set ℂ} (vo : IsOpen V) (zero : 0∈V)
    (sm : ContDiffOn ℝ ∞ s V) (pos : ∀ z∈V, 0<s z)
    (loc : ∀ z∈V, IsLocalDiffeomorphAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F z)
    (form : ∀ z∈V, ∀ u v : ℂ, pullbackMetricCoefficients g F z u v = s z * inner ℝ u v) :
    ∃ (k : ℂ→ℂ) (O : Set ℂ), IsOpen O ∧ (F 0 : ℂ)∈O ∧ k (F 0)=0 ∧
      ContDiffOn ℝ ∞ k O ∧ MapsTo k O V ∧ (∀ w∈O, (F (k w) : ℂ)=w) ∧
      ∀ (γ : ℝ→U) (t : ℝ), (γ t : ℂ)∈O → ContDiffAt ℝ ∞ (fun a => (γ a : ℂ)) t →
        HasGeodesicEquationAt g γ t →
        let α := fun a : ℝ => k (γ a)
        HasDerivAt (curvePhase α) (MetricKoszul.metricSpray (chartConformalForm s) (curvePhase α t)) t := by
  let φ := fun z : ℂ => (F z : ℂ)
  have lf : IsLocalDiffeomorphAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ φ 0 :=
    (loc 0 zero).comp 𝓘(ℝ,ℂ) ℂ ((isLocalDiffeomorph_subtype_val (I:=𝓘(ℝ,ℂ)) U) (F 0))
  let k := lf.localInverse
  let O := (k.source ∩ (k ⁻¹' V)) ∩ (U : Set ℂ)
  have sk : ContDiffOn ℝ ∞ k k.source := lf.contMDiffOn_localInverse.contDiffOn
  have oo : IsOpen O := (sk.continuousOn.isOpen_inter_preimage k.open_source vo).inter U.isOpen
  have kz : k (φ 0)=0 := lf.localInverse_left_inv lf.localInverse_mem_target
  have om : φ 0∈O := ⟨⟨lf.localInverse_mem_source,by simpa only [mem_preimage,kz] using zero⟩,(F 0).2⟩
  have sk' : ContDiffOn ℝ ∞ k O := sk.mono (fun _ h => h.1.1)
  have right : ∀ w∈O,φ (k w)=w := fun _ hw => lf.localInverse_right_inv hw.1.1
  have into : MapsTo k O V := fun _ hw => hw.1.2
  refine ⟨k,O,oo,om,kz,sk',into,right,?_⟩
  intro γ t ht sb eqn
  let b := pullbackMetricCoefficients g (extChartAt 𝓘(ℝ,ℂ) (γ t)).symm
  apply curvePhase_metric_transition (k:=k) (b:=b) oo vo _ _ _ sk' into _ _ ht sb (geodesic_phase_open_domain U g eqn)
  · exact (sm.smul contDiffOn_const).of_le (by simp)
  · intro z hz u v
    change s z * inner ℝ u v=s z * inner ℝ v u
    rw [real_inner_comm u v]
  · intro z hz
    refine ⟨s z,pos z hz,fun u => ?_⟩
    change s z * ‖u‖ * ‖u‖ ≤ s z * inner ℝ u u
    rw [real_inner_self_eq_norm_sq]
    ring_nf
    exact le_rfl
  · intro z hz
    have a := (k.isLocalDiffeomorphAt _ _ _ hz.1.1).isInvertible_mfderiv (by simp)
    rwa [mfderiv_eq_fderiv] at a
  · intro z hz u v
    have eqr : EqOn (F ∘ k) (extChartAt 𝓘(ℝ,ℂ) (γ t)).symm O := by
      intro w hw
      apply Subtype.ext
      exact (right w hw).trans (opens_model_extChartAt_symm_apply U (γ t) hw.2).symm
    have h := pullbackMetricCoefficients_fderiv_of_eqOn g oo hz
      ((sk'.contDiffAt (oo.mem_nhds hz)).differentiableAt (by simp))
      ((loc _ (into hz)).contMDiffAt.mdifferentiableAt (by simp)) eqr u v
    exact h.symm.trans (form _ (into hz) _ _)

#print axioms plane_geodesics_in_conformal_chart
end TwoAxisHelicoid.Paper

