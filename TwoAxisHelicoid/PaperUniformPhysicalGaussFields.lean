import TwoAxisHelicoid.PaperPhysicalChartGeodesicField
import TwoAxisHelicoid.PaperExhaustingBoundedHeightGeometry

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Manifold Bundle Topology Metric DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open scoped Topology Manifold ContDiff RealInnerProductSpace
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

theorem gauss_patch_composition_smoothOn {a : ℝ} (P : PhysicalGaussPatch a) {T : E3→L[ℝ]ℝ}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ℂ × E3→V}
    (pos : ∀ z, 0<T (P.W z)) (sf : ContDiffOn ℝ ∞ f {q : ℂ × E3 | 0<T q.2}) :
    ContDiffOn ℝ ∞ (fun z => f (P.G z,P.W z)) (ball (0:ℂ) (1/4096)) := by
  apply sf.comp _ (fun z _ => pos z)
  have sg : ContDiffOn ℝ ∞ P.G (ball 0 (1/4096)) := fun z hz =>
    ((show ContDiffAt ℂ ∞ P.G z from (P.analytic z hz).contDiffAt).restrict_scalars ℝ).contDiffWithinAt
  exact sg.prodMk P.smooth

theorem actual_gauss_patch_fields_have_uniform_jets {ι : Type} {T : E3 →L[ℝ] ℝ} (unit : ‖T‖≤1)
    {a c B : ℝ} (ap : 0<a) (cp : 0<c) (Y : ι→PhysicalStableHeightDisk T)
    (F : ι→ℂ→cm1OpenDisk 1) (P : ι→PhysicalGaussPatch a)
    (hw : ∀ i z, (P i).W z=(Y i).X (F i z)) (lower : ∀ i, c≤T ((P i).W 0))
    (bound : ∀ i, ‖(P i).W 0‖≤B)
    (loc : ∀ i z, z∈ball (0:ℂ) (1/4096) → IsLocalDiffeomorphAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (F i) z)
    (v : ι→E3) (vbound : ∃ B,∀ i,‖v i‖≤B) :
    ∃ V : ι → E3 × E3 → E3 × E3, UniformSmoothJetsAt V (fun i => ((P i).W 0,v i)) ∧
      ∀ i, ∀ᶠ y in 𝓝 (F i 0 : ℂ), ∀ (γ : ℝ→cm1OpenDisk 1) (t : ℝ), (γ t : ℂ)=y →
        ContDiffAt ℝ ∞ (fun r => (γ r : ℂ)) t → HasGeodesicEquationAt (Y i).heightMetric γ t →
        let X := fun r : ℝ => (Y i).X (γ r)
        HasDerivAt (curvePhase X) (V i (curvePhase X t)) t := by
  let W := fun i => (P i).W
  let s := fun i z => physicalGaussHeightDensity a T ((P i).G z,W i z)
  let x := fun _ : ι => (0:ℂ)
  let Q := fun i => (W i 0,v i)
  have zero : (0:ℂ)∈ball 0 (1/4096) := mem_ball_self (by norm_num)
  have pos (i : ι) (z : ℂ) : 0<T (W i z) := by rw [show W i z=(Y i).X (F i z) from hw i z];exact (Y i).positive _ (F i z).2
  obtain ⟨δ,dp,_,all⟩ := controlled_gauss_patches_bound_all_smooth_expressions ap cp T unit B
  have uj {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : ℂ × E3→V) (sf : ContDiffOn ℝ ∞ f {q : ℂ × E3 | 0<T q.2}) :
      UniformSmoothJetsAt (fun i z => f ((P i).G z,W i z)) x := by
    refine ⟨fun i => (gauss_patch_composition_smoothOn (P i) (pos i) sf).contDiffAt (isOpen_ball.mem_nhds zero),fun n => ?_⟩
    obtain ⟨M,h⟩ := all f sf n
    exact ⟨M,fun i => h _ (lower i) (bound i) 0 (mem_closedBall_self (by positivity))⟩
  have jw : UniformSmoothJetsAt W x := uj Prod.snd contDiff_snd.contDiffOn
  have js : UniformSmoothJetsAt s x := uj _ (physicalGaussHeightDensity_smooth ap T)
  have jr : UniformSmoothJetsAt (fun i z => (s i z)⁻¹) x := uj _ (inverse_physicalGaussHeightDensity_smooth ap T)
  have speed (i : ι) (d : ℂ) : (a⁻¹/2)*‖d‖≤‖fderiv ℝ (W i) 0 d‖ := by
    rw [show fderiv ℝ (W i) 0 d=fderiv ℝ (P i).W 0 d from rfl,(P i).physical_speed ap zero]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg d)
    nlinarith [mul_nonneg (inv_pos.mpr ap).le (Complex.normSq_nonneg ((P i).G 0))]
  obtain ⟨n,G,_,jf,jg,ids⟩ := physical_charts_have_uniform_thick_inverse W (by simp [E3]) jw (by positivity) speed
  let f := fun i (q : ℂ × ℝ) => W i q.1 + q.2 • n i
  let q := fun i => coordinateTangentLift (G i) (Q i)
  obtain ⟨B',hv⟩ := vbound
  have bQ : ∃ A,∀ i,‖Q i‖≤A := ⟨max B B',fun i => max_le_max (bound i) (hv i)⟩
  have jQ := coordinateTangentLift_uniform_jets G Q jg bQ
  have eqo : (fun i => (q i).1.1)=x := funext (fun i => congrArg Prod.fst (ids i).1)
  have eqg : (fun i => G i (Q i).1) = (fun _ => (0:ℂ × ℝ)) := funext (fun i => (ids i).1)
  have jv := thickChartSpray_uniform_jets s q (eqo.symm ▸ js) (eqo.symm ▸ jr) jQ.bounded_values
  refine ⟨fun i => pushedPhaseField (f i) (G i) (thickChartSpray (s i)),pushedPhaseField_uniform_jets f G _ Q (eqg.symm ▸ jf) jg jv bQ,?_⟩
  intro i
  exact conformal_chart_controls_nearby_physical_geodesics _ (Y i).heightMetric (fun y => (Y i).X y) (F i) (W i) (s i) (n i) (G i)
    isOpen_ball zero (P i).smooth (hw i) (gauss_patch_composition_smoothOn _ (pos i) (physicalGaussHeightDensity_smooth ap T))
    (fun z _ => physicalGaussHeightDensity_positive ap T _ (pos i z)) (loc i)
    (fun z hz => actual_height_metric_in_physical_gauss_chart (Y i) ap (P i) (funext (hw i)) (loc i z hz) hz)
    (jg.smooth i) (ids i).2.1

#print axioms actual_gauss_patch_fields_have_uniform_jets
end TwoAxisHelicoid.Paper

