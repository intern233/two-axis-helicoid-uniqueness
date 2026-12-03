import TwoAxisHelicoid.PaperPlanarRelativeTransversality
import TwoAxisHelicoid.PaperCircleBumpCharges
import TwoAxisHelicoid.PaperSurfaceChartRegularCircles

/-! A single small charge makes every touched off-diagonal pair transverse, on an
arbitrary Riemann surface. Transversality already established at other pairs survives. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Metric Bundle
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 2000000
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

def surfacePairTransverse (u : C(OrientationCircle,Y)) (a b : ℝ) : Prop :=
  (a:OrientationCircle)≠(b:OrientationCircle) → u (a:OrientationCircle)=u (b:OrientationCircle) →
    let c := chartAt ℂ (u (a:OrientationCircle))
    crossingDeterminant (deriv (c ∘ circleRealParameter u) a) (deriv (c ∘ circleRealParameter u) b)≠0

theorem chartBumped_preserves_regular_velocity_at_charge_zero
    (y : Y) (β : SurfaceCircleBump) (u w : RegularSpinCurve Y)
    (hu : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter u.map))
    (hw : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter w.map))
    (supp : tsupport β.charge⊆u.map ⁻¹' (chartAt ℂ y).source) (z : ℂ)
    (stays : ∀ p,u.map p∈(chartAt ℂ y).source → chartAt ℂ y (u.map p)+β.charge p*z∈(chartAt ℂ y).target)
    (wmap : ∀ p,w.map p=surfaceChartBumped (chartAt ℂ y) u.map β.charge z p)
    (t : ℝ) (zero : β.value (t:OrientationCircle)=0) :
    let f := circleRealParameter u.map
    let v := circleRealParameter w.map
    v t=f t ∧ deriv (chartAt ℂ (v t) ∘ v) t=deriv (chartAt ℂ (f t) ∘ f) t := by
  intro f v
  let c := chartAt ℂ y
  have ⟨pz,dz⟩ := β.charge_value_and_derivative_zero t zero
  have pv : v t=f t := (wmap _).trans (surfaceChartBumped_at_zero_value _ pz)
  refine ⟨pv,?_⟩
  by_cases m : f t∈c.source
  · have mv : v t∈c.source := pv.symm ▸ m
    have near : ∀ᶠ s in 𝓝 t,f s∈c.source := f.continuous.continuousAt (c.open_source.mem_nhds m)
    have coord : c ∘ v=ᶠ[𝓝 t] (fun s=>c (f s)+circleRealParameter β.charge s*z) := by
      filter_upwards [near] with s hs
      change c (w.map (s:OrientationCircle))=_
      rw [wmap]; exact surfaceChartBumped_coordinates stays hs
    have smooth := ((smoothSurfaceChart_at y m).comp t (hu t)).contDiffAt
    have d := ((smooth.differentiableAt (by simp)).hasDerivAt.add ((β.charge_smooth.differentiable (by simp) t).hasDerivAt.mul_const z)).deriv
    have eq : deriv (c ∘ v) t=deriv (c ∘ f) t := by
      rw [coord.deriv_eq]
      have d' : deriv (fun s => c (f s) + circleRealParameter β.charge s * z) t =
          deriv (c ∘ f) t + deriv (circleRealParameter β.charge) t * z := d
      rw [d', dz, zero_mul, add_zero]
    have ef := chartVelocity_complex_frame (⟨hu t,u.regular t⟩ : SmoothRegularSurfaceGerm f t) y m
    have ev := chartVelocity_complex_frame (⟨hw t,w.regular t⟩ : SmoothRegularSurfaceGerm v t) y mv
    dsimp only at ef ev
    have aux : ∀ (z0 : Y) (hz0 : z0 = f t) (mz0 : z0 ∈ c.source),
        (trivializationAt ℂ (TangentSpace 𝓘(ℂ)) y).continuousLinearEquivAt ℂ z0 mz0 (deriv (chartAt ℂ z0 ∘ v) t) =
          (trivializationAt ℂ (TangentSpace 𝓘(ℂ)) y).continuousLinearEquivAt ℂ (f t) m (deriv (chartAt ℂ (f t) ∘ f) t) →
        deriv (chartAt ℂ z0 ∘ v) t = deriv (chartAt ℂ (f t) ∘ f) t := by
      rintro _ rfl mz0 hL
      let L := (trivializationAt ℂ (TangentSpace 𝓘(ℂ)) y).continuousLinearEquivAt ℂ (f t) m
      exact L.injective hL
    exact aux (v t) pv mv (ev.symm.trans (eq.trans ef))
  · have ns : (t:OrientationCircle)∉tsupport β.charge := fun n=> m (supp n)
    have near := (QuotientAddGroup.continuous_mk : Continuous (fun s : ℝ=>(s:OrientationCircle))).continuousAt.eventually
      ((isClosed_tsupport β.charge).isOpen_compl.mem_nhds ns)
    have stable : v=ᶠ[𝓝 t] f := by
      filter_upwards [near] with s hs
      exact (wmap _).trans (surfaceChartBumped_at_zero_value _ (image_eq_zero_of_notMem_tsupport hs))
    rw [pv,(stable.fun_comp _).deriv_eq]

theorem surface_single_bump_regular_transversality (y : Y) (β : SurfaceCircleBump) (u : RegularSpinCurve Y)
    (hu : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter u.map))
    (supp : tsupport β.value⊆u.map ⁻¹' (chartAt ℂ y).source)
    (allow : ℂ→Prop) (allowed : ∀ᶠ z in 𝓝 (0:ℂ),allow z) :
    ∃ (z : ℂ) (w : RegularSpinCurve Y),allow z ∧
      ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter w.map) ∧ ContinuousMap.Homotopic u.map w.map ∧
      (∀ p,w.map p=surfaceChartBumped (chartAt ℂ y) u.map β.charge z p) ∧
      ∀ a b : ℝ,surfacePairTransverse u.map a b ∨ β.value (a:OrientationCircle)≠0 ∨ β.value (b:OrientationCircle)≠0 →
        surfacePairTransverse w.map a b := by
  let f := circleRealParameter u.map
  let c := chartAt ℂ y
  let θ := circleRealParameter β.charge
  let H := f ⁻¹' c.source
  have supQ : tsupport β.charge⊆u.map ⁻¹' c.source := β.charge_tsupport ▸ supp
  have choose := allowed.and ((surfaceChartBumped_stays_in_target (isClosed_tsupport β.charge).isCompact supQ).and
    (surfaceChartBumped_regular_homotopic_circles y u hu β.charge β.charge_smooth supQ))
  obtain ⟨ε,ep,per⟩ := Metric.mem_nhds_iff.mp choose
  have ds (t : ℝ) (m : t∈H) : DifferentiableAt ℝ (c ∘ f) t :=
    (((smoothSurfaceChart_at y m).comp t (hu t)).contDiffAt.differentiableAt (by simp))
  have dt (t : ℝ) (_ : t∈H) := β.charge_smooth.differentiable (by simp) t
  obtain ⟨z,hz,tr⟩ := plane_curves_generic_perturbation_transverse (c ∘ f) (c ∘ f) θ θ H H ds ds dt dt ε ep
  obtain ⟨ad,keep,w,hw,wmap,hom⟩ := per (by simpa only [mem_ball,dist_zero_right] using hz)
  refine ⟨z,w,ad,hw,hom,wmap,?_⟩
  let v := circleRealParameter w.map
  have membership (t : ℝ) : v t∈c.source ↔ f t∈c.source := by
    change w.map (t:OrientationCircle)∈c.source ↔ _
    rw [wmap]
    exact surfaceChartBumped_source_iff keep _
  have cv (t : ℝ) (m : t∈H) : c (v t)=c (f t)+θ t*z := by
    change c (w.map (t:OrientationCircle))=_
    rw [wmap]
    exact surfaceChartBumped_coordinates keep m
  have derivV (t : ℝ) (m : t∈H) : deriv (c ∘ v) t=deriv (fun s=>c (f s)+θ s*z) t := by
    have near : ∀ᶠ s in 𝓝 t,f s∈c.source := f.continuous.continuousAt (c.open_source.mem_nhds m)
    have eqv : c ∘ v =ᶠ[𝓝 t] fun s => c (f s) + θ s * z := near.mono (fun s h => cv s h)
    exact eqv.deriv_eq
  intro a b good diff same
  change v a=v b at same
  by_cases hit : β.value (a:OrientationCircle)≠0 ∨ β.value (b:OrientationCircle)≠0
  · have mem (t : ℝ) (hn : β.value (t:OrientationCircle)≠0) : t∈H := supp (subset_closure (show (t:OrientationCircle)∈Function.support β.value from hn))
    have pair : a∈H ∧ b∈H := by
      rcases hit with h|h
      · have h₁ := (membership a).mpr (mem _ h)
        exact ⟨mem _ h,(membership b).mp (same ▸ h₁)⟩
      · have h₂ := (membership b).mpr (mem _ h)
        exact ⟨(membership a).mp (same.symm ▸ h₂),mem _ h⟩
    have pos := tr a pair.1 b pair.2 (β.charge_distinguishes diff hit) ((cv a pair.1).symm.trans ((congrArg c same).trans (cv b pair.2)))
    let rg (t : ℝ) : SmoothRegularSurfaceGerm v t := ⟨hw t,w.regular t⟩
    apply (two_surface_germs_transverse_in_fixed_chart_iff (rg a) (rg b) same y ((membership a).mpr pair.1)).mp
    rw [derivV a pair.1,derivV b pair.2]
    exact pos
  · have o := good.resolve_right hit
    obtain ⟨za,zb⟩ := not_or.mp hit
    obtain ⟨pa,da⟩ := chartBumped_preserves_regular_velocity_at_charge_zero y β u w hu hw supQ z keep wmap a (not_not.mp za)
    obtain ⟨pb,db⟩ := chartBumped_preserves_regular_velocity_at_charge_zero y β u w hu hw supQ z keep wmap b (not_not.mp zb)
    change v a=f a at pa
    change v b=f b at pb
    have old := pa.symm.trans (same.trans pb)
    have orig := o diff old
    change crossingDeterminant (deriv (chartAt ℂ (v a) ∘ v) a) (deriv (chartAt ℂ (v a) ∘ v) b)≠0
    change deriv (chartAt ℂ (v b) ∘ v) b=deriv (chartAt ℂ (f b) ∘ f) b at db
    rw [←same,←old] at db
    rw [da,db]
    exact orig

end TwoAxisHelicoid.Paper
