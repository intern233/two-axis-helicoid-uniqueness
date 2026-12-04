import TwoAxisHelicoid.PaperActualCurvatureAtAffineFluxContact
import TwoAxisHelicoid.PaperSmoothContactQuadraticSupport
import TwoAxisHelicoid.PaperConformalPointwiseFluxChord
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace

/-- Quantitative first and second order physical consequences of the
smoothly penalized conical flux maximum on an actual conformal disk. -/
theorem smooth_conical_flux_contact_physical_curvature (Z:ℂ→E3)(F:ℂ→ℂ)(φ:E3→ℝ)(m:E3)(b:ℝ)
    (unit:‖m‖=1)(geo:∀z∈complexUnitDisk,HarmonicAt Z z ∧
      (inner ℝ (fderiv ℝ Z z 1) (fderiv ℝ Z z I)=0 ∧ ‖fderiv ℝ Z z 1‖=‖fderiv ℝ Z z I‖) ∧ Injective (fderiv ℝ Z z))
    (an:AnalyticOnNhd ℂ F complexUnitDisk)(rep:∀z∈complexUnitDisk,(F z).re=inner ℝ (Z z) m ∧ (F z).im=φ (Z z)+b)
    (p:cm1OpenDisk 1){κ a:ℝ}(kp:0≤κ)(ks:κ≤1/4)(ap:0≤a)(as:a≤1/8)
    (yp:0<‖Z p‖)(inside:‖Z p‖<1)
    (maximal:∀z∈range (fun q:cm1OpenDisk 1=>Z q),‖z‖≤1→
      inner ℝ z m-κ*‖z‖+1-Real.cos (a*φ z) ≤ inner ℝ (Z p) m-κ*‖Z p‖+1-Real.cos (a*φ (Z p))):
    let w:=m-(κ/‖Z p‖) • Z p
    surfaceCurvatureScale (physicalDiskCartesian Z) p≤4*κ/‖Z p‖+128*a^2 ∧
      ∀v:ℂ,|inner ℝ (fderiv ℝ Z p v) w|≤a*‖fderiv ℝ Z p v‖:=by
  intro w
  let t:=a*Real.sin (a*φ (Z p))
  let C:=κ/(2*‖Z p‖)+16*a^2
  have cp:0≤C:=by dsimp [C];positivity
  have ts:|t|≤a:=by
    change |a*Real.sin _|≤_
    rw [abs_mul,abs_of_nonneg ap]
    exact mul_le_of_le_one_right ap (Real.abs_sin_le_one _)
  have wn:3/4≤‖w‖:=by
    have h:=norm_sub_norm_le m ((κ/‖Z p‖) • Z p)
    rw [unit,norm_smul,Real.norm_of_nonneg (div_nonneg kp yp.le),div_mul_cancel₀ _ yp.ne'] at h
    exact (by linarith:3/4≤1-κ).trans h
  have zp:HarmonicAt Z (p:ℂ):=(geo p p.property).1
  have sm:ContDiffAt ℝ ∞ Z p:=by
    have eq:coordinateToEuclidean ∘ (surfaceCartesianEquiv ∘ Z)=Z:=funext fun _=>surfaceEuclidean_toCartesian _
    rw [←eq]
    apply coordinateToEuclidean.contDiff.contDiffAt.comp
    apply contDiffAt_pi.mpr
    intro j
    exact (_root_.HarmonicAt.analyticAt ((zp.comp_CLM surfaceCartesianEquiv.toContinuousLinearMap).comp_CLM (ContinuousLinearMap.proj j))).contDiffAt
  have near:∀ᶠ z in 𝓝 (p:ℂ),z∈complexUnitDisk:=isOpen_ball.mem_nhds p.property
  have cr:=(regular_disk_height_conjugate_local_chord Z F m unit geo an (fun z h=>(rep z h).1) p.property)
  have cap:∀ᶠ u in 𝓝 (p:ℂ),(inner ℝ (Z u) w+t*(F u).im)-(inner ℝ (Z p) w+t*(F p).im)≤C*‖Z u-Z p‖^2:=by
    filter_upwards [near,cr,sm.continuousAt.norm.tendsto.eventually (gt_mem_nhds inside)] with u hu c close
    have zrange:Z u∈range (fun p:cm1OpenDisk 1=>Z p):=mem_range_self (⟨u,hu⟩:cm1OpenDisk 1)
    have q:=smooth_contact_affine_conjugate_quadratic_bound m φ kp yp maximal (Z u) zrange close.le
    rw [(rep u hu).2,(rep _ p.property).2,add_sub_add_right_eq_sub,dist_eq_norm] at c
    have sq: (φ (Z u)-φ (Z p))^2≤(4*‖Z u-Z p‖)^2:=sq_le_sq' (abs_le.mp c).1 (abs_le.mp c).2
    have err:=mul_le_mul_of_nonneg_left sq (sq_nonneg a)
    rw [(rep u hu).2,(rep _ p.property).2]
    change inner ℝ (Z u-Z p) w+t*(φ (Z u)-φ (Z p))≤_ at q
    rw [inner_sub_left] at q
    dsimp [C]
    ring_nf at q err ⊢
    linarith only [q,err]
  have iso:=near.mono (fun u h=>(geo u h).2.1)
  have re:=near.mono (fun u h=>(rep u h).1)
  have val:=actual_disk_curvature_at_affine_flux_contact Z F m w t p unit wn (ts.trans as) cp sm zp (geo _ p.property).2.2 iso (an _ p.property) re cap
  refine ⟨val.trans_eq (by dsimp [C];ring),?_⟩
  let V(u:ℂ):=inner ℝ (Z u) w+t*(F u).im
  have vs:ContDiffAt ℝ ∞ V p:=(sm.inner ℝ contDiffAt_const).add (contDiffAt_const.mul (Complex.imCLM.contDiff.contDiffAt.comp _ ((an _ p.property).restrictScalars (𝕜:=ℝ)).contDiffAt))
  have critical:=(physical_quadratic_support_hessian sm vs cap).1
  intro v
  have first:=(physical_affine_height_conjugate_jets m w t sm (an _ p.property) re).1 v
  change fderiv ℝ V p v=_ at first
  rw [critical] at first
  have h:inner ℝ (fderiv ℝ Z p v) w=t*inner ℝ (fderiv ℝ Z p (I*v)) m:=by
    change 0=_ at first
    linarith
  rw [h,abs_mul]
  have sv:=complex_linear_parameter_conformal_speed (fderiv ℝ Z p) (geo _ p.property).2.1.1 (geo _ p.property).2.1.2
  have ih:=abs_real_inner_le_norm (fderiv ℝ Z p (I*v)) m
  rw [unit,mul_one,sv,norm_mul,Complex.norm_I,one_mul,←sv] at ih
  exact mul_le_mul ts ih (abs_nonneg _) ap
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.smooth_conical_flux_contact_physical_curvature
