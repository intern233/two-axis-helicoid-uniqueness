import TwoAxisHelicoid.PaperPeriodicCurveHomologyCuts

/-! True tangent paths of real-parameterized closed smooth curves and their affine restrictions. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Metric Filter Topology Bundle CategoryTheory
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1900000

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

def smoothCurveGermTangent (f : ℝ → Y) (t : ℝ) (r : SmoothRegularSurfaceGerm f t) :
    SurfaceNonzeroTangent Y :=
  ⟨⟨f t,deriv (chartAt ℂ (f t) ∘ f) t⟩,r.regular⟩

def smoothCurveRealTangent (f : ℝ → Y) (r : ∀ t,SmoothRegularSurfaceGerm f t) : C(ℝ,SurfaceNonzeroTangent Y) := by
  refine ⟨fun t=>smoothCurveGermTangent f t (r t),?_⟩
  apply Continuous.subtype_mk
  rw [continuous_iff_continuousAt]
  intro t
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨(r t).smooth.continuousAt,?_⟩
  let y := f t
  let e := chartAt ℂ y
  have c : ContDiffAt ℝ ∞ (e ∘ f) t := (contMDiffAt_iff_target.mp (r t).smooth).2.contDiffAt
  have cd : ContinuousAt (deriv (e ∘ f)) t :=
    (c.fderiv_right (m:=0) (by simp)).continuousAt.clm_apply (continuousAt_const (y:=(1:ℝ)))
  apply cd.congr_of_eventuallyEq
  filter_upwards [(r t).smooth.continuousAt (e.open_source.mem_nhds (mem_chart_source ℂ y))] with s hs
  exact actual_curve_germ_tangent_chart (r s) y hs

def scaledCurveRealTangent (a : ℝ) (ha : a≠0) (f : ℝ → Y) (r : ∀ t,SmoothRegularSurfaceGerm f t) :=
  (nonzeroTangentScaleMap (Y:=Y) a ha).comp (smoothCurveRealTangent f r)

theorem scaledRealCircleTangent_periodic (u : C(OrientationCircle,Y))
    (reg : ∀ t,SmoothRegularSurfaceGerm (circleRealParameter u) t) (a : ℝ) (nz : a≠0) :
    Function.Periodic (scaledCurveRealTangent a nz (circleRealParameter u) reg) 1 := by
  intro t
  apply Subtype.ext
  refine Bundle.TotalSpace.ext (circleRealParameter_periodic u t) ?_
  apply heq_of_eq
  change (a:ℂ) • surfaceCurveVelocity u (t+1)=(a:ℂ) • surfaceCurveVelocity u t
  rw [surfaceCurveVelocity_periodic]

theorem genuineTangentClass_scaled_edge (u : RegularSpinCurve Y)
    (smooth : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter u.map))
    (a : ℝ) (ha : 0<a) :
    let r := fun t=> (⟨smooth t,u.regular t⟩ : SmoothRegularSurfaceGerm (circleRealParameter u.map) t)
    (geometricSingularComplex (SurfaceNonzeroTangent Y)).homologyι 1 u.tangentClass=
      affineCurveEdge (scaledCurveRealTangent a ha.ne' (circleRealParameter u.map) r) 0 1 := by
  intro r
  change (geometricSingularComplex (SurfaceNonzeroTangent Y)).homologyι 1
    (geometricLoopHomologyClass u.tangentLoop)=_
  rw [←geometricLoopHomologyClass_positive_tangent_scale a ha u.tangentLoop,generalLoopClass_opcycles]
  apply generalPathEdgeClass_congr_points
  intro t
  rw [affineCurveSegment_apply]
  simp only [mul_zero,zero_add,mul_one]
  rfl

/-- If an actual curve on a nondegenerate closed interval agrees with an affine change of
another curve, their genuine (possibly rescaled) tangent vectors coincide even at the two
endpoints. The derivative comparison at an endpoint uses uniqueness of the one-sided derivative. -/
theorem scaled_germ_tangent_of_affine_agreement {f g : ℝ → Y} {t low hi : ℝ} (lt : low<hi)
    (ht : t∈Icc low hi) (r : ℝ → ℝ) (d k l : ℝ) (kd : k*d=l)
    (nk : k≠0) (nl : l≠0) (dr : HasDerivAt r d t) (rf : SmoothRegularSurfaceGerm f t)
    (rg : SmoothRegularSurfaceGerm g (r t)) (eq : EqOn f (g ∘ r) (Icc low hi)) :
    scaleNonzeroTangent k nk (smoothCurveGermTangent f t rf) =
      scaleNonzeroTangent l nl (smoothCurveGermTangent g (r t) rg) := by
  have hb : f t=g (r t) := eq ht
  apply Subtype.ext
  apply Bundle.TotalSpace.ext hb
  apply heq_of_eq
  change (k:ℂ) • deriv (chartAt ℂ (f t) ∘ f) t=(l:ℂ) • deriv (chartAt ℂ (g (r t)) ∘ g) (r t)
  rw [hb]
  let c := chartAt ℂ (g (r t))
  have uv := uniqueDiffOn_Icc lt t ht
  have fsm : ContDiffAt ℝ ∞ (c ∘ f) t := by
    have h : ContDiffAt ℝ ∞ (chartAt ℂ (f t) ∘ f) t := (contMDiffAt_iff_target.mp rf.smooth).2.contDiffAt
    change ContDiffAt ℝ ∞ (chartAt ℂ (g (r t)) ∘ f) t
    rw [←hb]
    exact h
  have gsm : ContDiffAt ℝ ∞ (c ∘ g) (r t) := (contMDiffAt_iff_target.mp rg.smooth).2.contDiffAt
  have hcomp := (gsm.differentiableAt (by simp)).hasDerivAt.scomp t dr
  have values : EqOn (c ∘ f) ((c ∘ g) ∘ r) (Icc low hi) :=
    fun s hs=>congrArg c (eq hs)
  have deq : deriv (c ∘ f) t=d • deriv (c ∘ g) (r t) := by
    calc
      deriv (c ∘ f) t=derivWithin (c ∘ f) (Icc low hi) t := ((fsm.differentiableAt (by simp)).derivWithin uv).symm
      _ = derivWithin ((c ∘ g) ∘ r) (Icc low hi) t := derivWithin_congr values (values ht)
      _ = _ := hcomp.hasDerivWithinAt.derivWithin uv
  change (k:ℂ) • deriv (c ∘ f) t=(l:ℂ) • deriv (c ∘ g) (r t)
  rw [deq,Complex.real_smul,smul_eq_mul,smul_eq_mul,←mul_assoc,←Complex.ofReal_mul,kd]

/-- The fixed-chart test for a genuine scaled tangent, expressed by the actual derivative
of the original curve in that chart. -/
theorem scaled_germ_tangent_mem_region {f : ℝ → Y} {t a : ℝ} (r : SmoothRegularSurfaceGerm f t)
    (na : a≠0) (y : Y) {U : Set Y} {A : Set ℂ} (inc : U⊆(chartAt ℂ y).source)
    (hp : f t∈U) (ha : (a:ℂ)*deriv (chartAt ℂ y ∘ f) t∈A) :
    scaleNonzeroTangent a na (smoothCurveGermTangent f t r) ∈
      nonzeroTangentChartRegion (trivializationAt ℂ (TangentSpace 𝓘(ℂ)) y) U A := by
  refine ⟨hp,?_⟩
  let e := trivializationAt ℂ (TangentSpace 𝓘(ℂ)) y
  let d : TangentSpace 𝓘(ℂ) (f t) := deriv (chartAt ℂ (f t) ∘ f) t
  have hmem : f t∈e.baseSet := inc hp
  have h := actual_curve_germ_tangent_chart r y (inc hp)
  change (e ⟨f t,d⟩).2=deriv (chartAt ℂ y ∘ f) t at h
  rw [←h] at ha
  change (e ⟨f t,(a:ℂ) • d⟩).2∈A
  rw [e.apply_eq_prod_continuousLinearEquivAt ℂ (f t) hmem,map_smul]
  rw [e.apply_eq_prod_continuousLinearEquivAt ℂ (f t) hmem] at ha
  exact ha

end TwoAxisHelicoid.Paper
