import TwoAxisHelicoid.WeightedHorizontalExponent
import TwoAxisHelicoid.PolynomialGaussHorizontalRay

namespace TwoAxisHelicoid
open Complex Set Filter Bornology Topology
open scoped ComplexConjugate Topology

/-- Two opposite parameter rays on an embedded surface with true height
have disjoint horizontal projections for all sufficiently large positive
values of the ray parameters. -/
theorem opposite_height_rays_eventually_disjoint {Y : ℂ → Fin 3 → ℝ} {R h : ℝ}
    (inj : InjOn Y {w : ℂ | R<‖w‖}) (height : ∀ᶠ w in cobounded ℂ, Y w 2=h+w.re)
    {v : ℂ} (vn : v≠0) (vr : v.re=0) :
    ∃ a : ℝ, ∀ t≥a, ∀ u≥a, spatialGraphProjection 0 1 (Y (heightParameterRay v t))≠
      spatialGraphProjection 0 1 (Y (heightParameterRay (-v) u)) := by
  have both : ∀ᶠ w in cobounded ℂ, R<‖w‖ ∧ Y w 2=h+w.re :=
    (tendsto_norm_cobounded_atTop.eventually_gt_atTop R).and height
  obtain ⟨a,ev⟩ := eventually_atTop.mp (((heightRay_at_infinity vn).eventually both).and
    (((heightRay_at_infinity (neg_ne_zero.mpr vn)).eventually both).and (eventually_gt_atTop (0:ℝ))))
  refine ⟨a,fun t ht u hu same => ?_⟩
  have eq : Y (heightParameterRay v t)=Y (heightParameterRay (-v) u) := by
    funext j
    fin_cases j
    · exact congrArg Complex.re same
    · exact congrArg Complex.im same
    · change Y (heightParameterRay v t) 2=Y (heightParameterRay (-v) u) 2
      rw [(ev t ht).1.2,(ev u hu).2.1.2]
      simp [heightParameterRay,Complex.mul_re,vr]
  have hit := inj (ev t ht).1.1 (ev u hu).2.1.1 eq
  change (t:ℂ)*v=(u:ℂ)*(-v) at hit
  rw [mul_neg,←neg_mul] at hit
  have impossible := congrArg Complex.re (mul_right_cancel₀ vn hit)
  simp only [ofReal_re,neg_re] at impossible
  linarith [(ev t ht).2.2,(ev u hu).2.2]

private theorem real_weighted_ray {Y : ℂ → Fin 3 → ℝ} {m : ℤ} (mn : m≠0)
    {a : ℝ} (an : a≠0) {v : ℂ} (vn : v≠0) (pure : conj v= -v) (vr : v.re=0)
    {B : ℂ → ℂ} (ba : AnalyticAt ℂ B 0) (bn : B 0≠0)
    (forms : ∀ᶠ w in cobounded ℂ, HasFDerivAt Y
      (nullRealDerivative (weierstrassTriple (w^m*exp ((a:ℂ)*w)*B w⁻¹) 1)) w) :
    Nonempty (MeasuredAngularRay (fun t => spatialGraphProjection 0 1 (Y (heightParameterRay v t)))
      (((a:ℂ)*v).im)) := by
  let b (s : ℝ) := v^m*B (v⁻¹*(s:ℂ))
  have at_zero : v⁻¹*((0:ℝ):ℂ)=0 := by simp
  have line : DifferentiableAt ℝ (fun s : ℝ => v⁻¹*(s:ℂ)) 0 := Complex.ofRealCLM.differentiableAt.const_mul _
  have realB : AnalyticAt ℝ B 0 := ba.restrictScalars
  have along : DifferentiableAt ℝ B (v⁻¹*((0:ℝ):ℂ)) := by rw [at_zero]; exact realB.differentiableAt
  have db : DifferentiableAt ℝ b 0 := (along.comp (f:=fun s : ℝ => v⁻¹*(s:ℂ)) 0 line).const_mul _
  have non : b 0≠0 := by simpa only [b,at_zero] using mul_ne_zero (zpow_ne_zero m vn) bn
  apply signed_polynomial_gauss_ray (b:=b) (v:=v) m mn (by simp [Complex.mul_re,vr])
    (mul_ne_zero (ofReal_ne_zero.mpr an) vn) vn pure db non
  filter_upwards [exterior_horizontal_ray_derivative forms vn] with t d
  have eq : (heightParameterRay v t)^m*exp ((a:ℂ)*heightParameterRay v t)*B (heightParameterRay v t)⁻¹=
      exponentialPowerRay m ((a:ℂ)*v) t*b t⁻¹ := by
    simp only [heightParameterRay,mul_zpow,mul_inv_rev,exponentialPowerRay,ofReal_zpow,
      ofReal_inv,b,show (a:ℂ)*((t:ℂ)*v)=(a:ℂ)*v*t by ring]
    ring
  simpa only [eq] using d

/-- On a proper embedded true-height end, a nonzero exponent is purely
imaginary for every integer Gauss power. For a real exponent with a
nonzero power, the two rays escape with opposite angular velocities
in the same physical horizontal plane. -/
theorem embedded_weighted_height_frequency {Y : ℂ → Fin 3 → ℝ} {R h : ℝ}
    (inj : InjOn Y {w : ℂ | R<‖w‖})
    (properEnd : Tendsto (fun w => ‖Y w‖) (cobounded ℂ) atTop)
    (height : ∀ᶠ w in cobounded ℂ, Y w 2=h+w.re) (m : ℤ) {c : ℂ}
    {B : ℂ → ℂ} (ba : AnalyticAt ℂ B 0) (bn : B 0≠0)
    (forms : ∀ᶠ w in cobounded ℂ, HasFDerivAt Y
      (nullRealDerivative (weierstrassTriple (w^m*exp (c*w)*B w⁻¹) 1)) w) : c.re=0 := by
  by_cases noPower : m=0
  · apply embedded_height_exterior_forces_imaginary_exponent inj properEnd height ba bn
    simpa only [noPower,zpow_zero,one_mul] using forms
  by_cases imaginary : c.im≠0
  · exact embedded_weighted_height_exponent inj height m imaginary ba.continuousAt bn forms
  by_contra realNonzero
  have pureReal : c=(c.re:ℂ) := Complex.ext rfl (by simpa using (not_ne_iff.mp imaginary))
  have data : ∀ᶠ w in cobounded ℂ, HasFDerivAt Y
      (nullRealDerivative (weierstrassTriple (w^m*exp ((c.re:ℂ)*w)*B w⁻¹) 1)) w := by
    simpa only [←pureReal] using forms
  obtain ⟨left⟩ := real_weighted_ray noPower realNonzero I_ne_zero (by simp) (by simp) ba bn data
  obtain ⟨right⟩ := real_weighted_ray noPower realNonzero (neg_ne_zero.mpr I_ne_zero) (by simp) (by simp) ba bn data
  have l : MeasuredAngularRay (fun t => spatialGraphProjection 0 1 (Y (heightParameterRay I t))) c.re := by
    simpa using left
  have r : MeasuredAngularRay (fun t => spatialGraphProjection 0 1 (Y (heightParameterRay (-I) t))) (-c.re) := by
    simpa using right
  obtain ⟨a,sep⟩ := opposite_height_rays_eventually_disjoint inj height I_ne_zero (by simp)
  obtain ⟨t,ht,u,hu,eq⟩ := opposite_measured_angular_rays_intersect realNonzero l r a
  exact sep t ht u hu eq

end TwoAxisHelicoid
