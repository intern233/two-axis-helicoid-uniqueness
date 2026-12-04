import TwoAxisHelicoid.PaperCollarChartNormalVelocity
import TwoAxisHelicoid.PaperCircleBumpCharges

/-! Jointly smooth extensions off the real parameter axis. A bump in a
holomorphic chart moves by i times the geometric tangent with nonnegative weight. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle
open scoped Topology ContDiff Manifold
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

abbrev SpinThickMap (Y : Type) := OrientationCircle × ℝ→Y
def spinThickParameter (F : SpinThickMap Y) (z : ℂ) : Y := F ((z.re:OrientationCircle),z.im)

structure SpinNormalThickening (u : RegularSpinCurve Y) (F : SpinThickMap Y) (a : OrientationCircle→ℝ) : Prop where
  center : ∀ t,F (t,0)=u.map t
  smooth : ∀ t : ℝ,ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (spinThickParameter F) (t:ℂ)
  radial : ∀ (t : ℝ) (y : Y),u.map (t:OrientationCircle)∈(chartAt ℂ y).source →
    HasDerivAt (fun s : ℝ=>chartAt ℂ y (F ((t:OrientationCircle),s)))
      ((a (t:OrientationCircle):ℂ)*I*deriv (chartAt ℂ y ∘ circleRealParameter u.map) t) 0

omit [IsManifold 𝓘(ℂ) ω Y] in
theorem spinNormalThickening_start (u : RegularSpinCurve Y) (su : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter u.map)) :
    SpinNormalThickening u (fun p=>u.map p.1) (fun _=>0) := by
  refine ⟨fun _=>rfl,fun t=>?_,fun t y _=>?_⟩
  · change ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter u.map ∘ Complex.re) (t:ℂ)
    exact (su t).comp (t:ℂ) Complex.reCLM.contDiff.contMDiff.contMDiffAt
  · simpa using hasDerivAt_const (0:ℝ) (chartAt ℂ y (u.map (t:OrientationCircle)))

def spinThickChartBump (u : RegularSpinCurve Y) (F : SpinThickMap Y) (y : Y) (β : SurfaceCircleBump) (p : OrientationCircle×ℝ) : Y := by
  classical
  let c := chartAt ℂ y
  exact if F p∈c.source then c.symm (c (F p)+(p.2:ℂ)*(β.value p.1:ℂ)*I*spinNormalVelocity u.map c p.1) else F p

omit [IsManifold 𝓘(ℂ) ω Y] in
theorem spinThickChartBump_unchanged {u : RegularSpinCurve Y} {F : SpinThickMap Y} {y : Y} {β : SurfaceCircleBump}
    (p : OrientationCircle×ℝ) (zero : p.2=0 ∨ β.value p.1=0) : spinThickChartBump u F y β p=F p := by
  classical
  by_cases m : F p∈(chartAt ℂ y).source
  · rcases zero with z|z <;> simp [spinThickChartBump,m,z,(chartAt ℂ y).left_inv m]
  · simp [spinThickChartBump,m]

theorem spinThickChartBump_smooth {u : RegularSpinCurve Y} {F : SpinThickMap Y} {a : OrientationCircle→ℝ}
    (old : SpinNormalThickening u F a) (su : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter u.map))
    (y : Y) (β : SurfaceCircleBump) (sup : tsupport β.value⊆u.map ⁻¹' (chartAt ℂ y).source) (t : ℝ) :
    ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (spinThickParameter (spinThickChartBump u F y β)) (t:ℂ) := by
  let c := chartAt ℂ y
  let p := fun z : ℂ=>(z.re:OrientationCircle)
  let G := spinThickParameter F
  have g0 : G (t:ℂ)=u.map (t:OrientationCircle) := by simpa [G,spinThickParameter] using old.center (t:OrientationCircle)
  by_cases m : (t:OrientationCircle)∈tsupport β.value
  · have src : G (t:ℂ)∈c.source := g0 ▸ sup m
    let f := circleRealParameter u.map
    let B := fun z : ℂ=>c (G z)+(z.im:ℂ)*(β.value (p z):ℂ)*I*spinNormalVelocity u.map c (p z)
    have coord : ContDiffAt ℝ ∞ (c ∘ G) (t:ℂ) := ((smoothSurfaceChart_at y src).comp _ (old.smooth t)).contDiffAt
    have cm : f t∈c.source := sup m
    have uc : ContDiffAt ℝ ∞ (c ∘ f) t := ((smoothSurfaceChart_at y cm).comp t (su t)).contDiffAt
    have dc : ContDiffAt ℝ ∞ (deriv (c ∘ f)) t := uc.derivWithin (by simp)
    have nv : ContDiffAt ℝ ∞ (fun z : ℂ=>spinNormalVelocity u.map c (p z)) (t:ℂ) := by
      change ContDiffAt ℝ ∞ (deriv (c ∘ f) ∘ Complex.re) (t:ℂ)
      exact dc.comp (t:ℂ) Complex.reCLM.contDiff.contDiffAt
    have bw : ContDiffAt ℝ ∞ (fun z : ℂ=>(β.value (p z):ℂ)) (t:ℂ) := by
      change ContDiffAt ℝ ∞ (Complex.ofReal ∘ (circleRealParameter β.value ∘ Complex.re)) (t:ℂ)
      exact Complex.ofRealCLM.contDiff.contDiffAt.comp _ (β.smooth.contDiffAt.comp _ Complex.reCLM.contDiff.contDiffAt)
    have im : ContDiffAt ℝ ∞ (fun z : ℂ=>(z.im:ℂ)) (t:ℂ) :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp _ Complex.imCLM.contDiff.contDiffAt
    have sb : ContDiffAt ℝ ∞ B (t:ℂ) := coord.add (((im.mul bw).mul contDiffAt_const).mul nv)
    have target : B (t:ℂ)∈c.target := by simpa [B] using c.map_source src
    have eq : spinThickParameter (spinThickChartBump u F y β) =ᶠ[𝓝 (t:ℂ)] c.symm ∘ B := by
      filter_upwards [(old.smooth t).continuousAt (c.open_source.mem_nhds src)] with z zm
      change spinThickChartBump u F y β (p z,z.im)=_
      simp only [spinThickChartBump,show F (p z,z.im)∈(chartAt ℂ y).source from zm,↓reduceIte]
      rfl
    exact ((smoothSurfaceChartInverse_at y target).comp _ sb.contMDiffAt).congr_of_eventuallyEq eq
  · have cp : Continuous p := QuotientAddGroup.continuous_mk.comp Complex.continuous_re
    have outside : p (t:ℂ)∈(tsupport β.value)ᶜ := m
    have eq : spinThickParameter (spinThickChartBump u F y β) =ᶠ[𝓝 (t:ℂ)] G := by
      filter_upwards [cp.continuousAt ((isClosed_tsupport β.value).isOpen_compl.mem_nhds outside)] with z hz
      apply spinThickChartBump_unchanged
      exact Or.inr (image_eq_zero_of_notMem_tsupport hz)
    exact (old.smooth t).congr_of_eventuallyEq eq

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinThickChartBump_smooth
