import TwoAxisHelicoid.PaperCanonicalSurfaceAreaIgnoresTheCutLocusAndEveryIntrinsicBallIntegralPullsBackOnceToTheMinimizingSlitStar
set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Complex Manifold Bundle Metric Filter MeasureTheory Topology
open scoped ContDiff Manifold Topology ENNReal TwoAxisHelicoid.PlateauOperators
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
  DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- Fubini in principal polar coordinates on a region with a continuous
variable radial endpoint. No regularity of its polar boundary curve beyond
continuity is required. -/
theorem planar_integration_on_a_continuously_truncated_slit_star
    {τ:ℝ→ℝ}(ct:Continuous τ){R:ℝ}(bounds:∀θ,τ θ∈Icc 0 R)
    {G:ℂ→ℝ}(cg:ContinuousOn G (closedBall (0:ℂ) R)):
    IntegrableOn (fun θ=>∫t in (0:ℝ)..τ θ,t*G (t • diskCutFreeDir θ)) (Ioo (-Real.pi) Real.pi) ∧
    (∫z in {z:ℂ|z∈slitPlane ∧ ‖z‖<τ z.arg},G z)=
      ∫θ in Ioo (-Real.pi) Real.pi,∫t in (0:ℝ)..τ θ,t*G (t • diskCutFreeDir θ):=by
  classical
  let U:Set ℂ:={z|z∈slitPlane ∧ ‖z‖<τ z.arg}
  let H:=fun v:ℝ×ℝ=>v.1*G (v.1 • diskCutFreeDir v.2)
  let P:=fun v:ℝ×ℝ=>v.1 • diskCutFreeDir v.2
  let D:Set (ℝ×ℝ):={v|v.1<τ v.2}
  let T:Set ℝ:=Ioo 0 R
  let I:Set ℝ:=Ioo (-Real.pi) Real.pi
  have md:MeasurableSet D:=(isOpen_lt continuous_fst (ct.comp continuous_snd)).measurableSet
  have op:IsOpen U:=by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    exact inter_mem (isOpen_slitPlane.mem_nhds hz.1) (continuous_norm.continuousAt.eventually_lt
      (ct.continuousAt.comp (continuousAt_arg hz.1)) hz.2)
  have sub:U⊆ball (0:ℂ) R:=fun z hz=>mem_ball_zero_iff.mpr (hz.2.trans_le (bounds z.arg).2)
  have cg':IntegrableOn G (ball (0:ℂ) R):=(cg.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have pre:(∫z in U,G z)=∫z in ball (0:ℂ) R,U.indicator G z:=by
    rw [integral_indicator op.measurableSet,Measure.restrict_restrict_of_subset sub]
  have cp:Continuous P:=continuous_fst.smul (disk_cut_free_dir_continuous.comp continuous_snd)
  have eqp(v:ℝ×ℝ):P v=circleMap 0 v.1 v.2:=by simp [P,diskCutFreeDir,circleMap,Complex.real_smul]
  have eqv(v:ℝ×ℝ):P v=Complex.polarCoord.symm v:=by simp [P,diskCutFreeDir,Complex.real_smul,Complex.exp_mul_I,mul_add]
  have chk(v:ℝ×ℝ)(ht:v.1∈T)(hi:v.2∈I):P v∈U ↔ v∈D:=by
    have vt:v∈Complex.polarCoord.target:=⟨ht.1,hi⟩
    have vs:=Complex.polarCoord.map_target vt
    have ident:=Complex.polarCoord.right_inv vt
    rw [←eqv,Complex.polarCoord_apply] at ident
    have normEq:=congrArg Prod.fst ident
    have argEq:=congrArg Prod.snd ident
    change (P v∈slitPlane ∧ ‖P v‖<τ (P v).arg) ↔ v.1<τ v.2
    rw [show ‖P v‖=v.1 from normEq,show (P v).arg=v.2 from argEq,and_iff_right (show P v∈slitPlane from eqv v ▸ vs)]
  have swap:Integrable (uncurry (fun r θ=>D.indicator H (r,θ))) ((volume.restrict T).prod (volume.restrict I)):=by
    rw [Measure.prod_restrict]
    let K:=Icc (0:ℝ) R ×ˢ Icc (-Real.pi) Real.pi
    have m:MapsTo P K (closedBall (0:ℂ) R):=fun v hv=>mem_closedBall_zero_iff.mpr ((disk_cut_free_smul_dir_norm hv.1.1 v.2).trans_le hv.1.2)
    have hcont:ContinuousOn H K:=continuous_fst.continuousOn.mul (cg.comp cp.continuousOn m)
    exact ((hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)).indicator md
  have innerEq(θ:ℝ):(∫r in T,D.indicator H (r,θ))=∫r in (0:ℝ)..τ θ,r*G (r • diskCutFreeDir θ):=by
    have eq:(fun r=>D.indicator H (r,θ))=(Iio (τ θ)).indicator (fun r=>H (r,θ)):=by
      funext r;by_cases h:r<τ θ
      · exact (indicator_of_mem (show (r,θ)∈D from h) H).trans (indicator_of_mem (show r∈Iio (τ θ) from h) (fun x=>H (x,θ))).symm
      · exact (indicator_of_notMem (show (r,θ)∉D from h) H).trans (indicator_of_notMem (show r∉Iio (τ θ) from h) (fun x=>H (x,θ))).symm
    have eqDom:T∩Iio (τ θ)=Ioo 0 (τ θ):=by
      ext t;change ((0<t ∧ t<R) ∧ t<τ θ) ↔ 0<t ∧ t<τ θ
      exact ⟨fun h=>⟨h.1.1,h.2⟩,fun h=>⟨⟨h.1,h.2.trans_le (bounds θ).2⟩,h.2⟩⟩
    rw [eq,setIntegral_indicator measurableSet_Iio,eqDom,intervalIntegral.integral_of_le (bounds θ).1,integral_Ioc_eq_integral_Ioo]
  refine ⟨swap.integral_prod_right.congr (Eventually.of_forall innerEq),?_⟩
  rw [pre,integral_ball_zero_eq_integral_circle (cg'.indicator op.measurableSet)]
  change (∫r in T,r • ∫θ in I,U.indicator G (circleMap 0 r θ))=_
  calc
    _ = ∫r in T,∫θ in I,D.indicator H (r,θ):=by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro r hr
      change r • (∫θ in I,U.indicator G (circleMap 0 r θ))=_
      rw [←integral_smul]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro θ hi
      change r*U.indicator G (circleMap 0 r θ)=D.indicator H (r,θ)
      rw [←eqp (r,θ)]
      by_cases d:(r,θ)∈D
      · rw [indicator_of_mem d,indicator_of_mem ((chk _ hr hi).mpr d)]
      · rw [indicator_of_notMem d,indicator_of_notMem (mt (chk _ hr hi).mp d),mul_zero]
    _ = ∫θ in I,∫r in T,D.indicator H (r,θ):=integral_integral_swap swap
    _ = _:=by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro θ _
      exact innerEq θ
end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.planar_integration_on_a_continuously_truncated_slit_star


