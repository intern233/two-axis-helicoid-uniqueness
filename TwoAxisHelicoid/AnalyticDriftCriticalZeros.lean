import TwoAxisHelicoid.ContactArcsPolar

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Real Set Filter Topology Metric Function InnerProductSpace
open scoped Topology ContDiff Laplacian

/-- A nonzero analytic solution of the minimal-sheet drift equation has
regular zeros arbitrarily near a critical zero. Equivalently, if every
nearby zero is critical, the whole germ vanishes. This is proved from
the actual harmonic leading term and a continued simple angular root. -/
theorem analytic_drift_all_zeros_critical_rigid {f A B : ℂ → ℝ} {a : ℂ}
    (analytic : AnalyticAt ℝ f a) (zero : f a=0) (flat : fderiv ℝ f a=0)
    (ca : ContinuousAt A a) (cb : ContinuousAt B a)
    (pde : ∀ᶠ z in 𝓝 a,(Δ f) z=A z*planePartial 1 f z+B z*planePartial I f z)
    (critical : ∀ᶠ z in 𝓝 a,f z=0 → fderiv ℝ f z=0) : f=ᶠ[𝓝 a] 0 := by
  by_contra nonzero
  obtain ⟨n,C,H,R,n2,cn,Rp,sh,profile,form⟩ :=
    analytic_drift_germ_radial_normal_form analytic zero flat nonzero ca cb pde
  let θ := contactArmAngle n C 0
  let K := fun p:ℝ × ℝ => H (p.1,circleMap 0 1 p.2)
  have smoothK : ContDiff ℝ ∞ K :=
    sh.comp (contDiff_fst.prodMk ((contDiff_circleMap 0 1).comp contDiff_snd))
  have profileK (t:ℝ) : K (0,t)=(C*(circleMap 0 1 t)^n).re := profile _
  have root : K (0,θ)=0 := (profileK _).trans
    ((contact_circle_zero_iff cn (by omega : 0<n)).mpr ⟨0,rfl⟩)
  have derivativeθ : fderiv ℝ K (0,θ) (0,1)≠0 := by
    have dz := (smoothK.differentiable (by norm_num) (0,θ)).hasFDerivAt.comp_hasDerivAt θ
      ((hasDerivAt_const θ (0:ℝ)).prodMk (hasDerivAt_id θ))
    have tr := contact_circle_zero_transverse cn (by omega : 0<n)
      ((profileK θ).symm.trans root)
    have dz' : deriv (fun t:ℝ => K (0,t)) θ=fderiv ℝ K (0,θ) (0,1) := dz.deriv
    rw [← funext profileK,dz'] at tr
    exact tr
  obtain ⟨φ,sφ,φzero,roots,_⟩ := regular_plane_zero_graph (n:=∞) (by simp)
    smoothK.contDiffAt root derivativeθ
  let γ := fun r:ℝ => a+r•circleMap 0 1 (φ r)
  have γzero : γ 0=a := by simp [γ]
  have cγ : ContinuousAt γ 0 :=
    continuousAt_const.add (continuousAt_id.smul ((continuous_circleMap 0 1).continuousAt.comp sφ.continuousAt))
  have ccurve : ContinuousAt (fun r:ℝ => (r,φ r)) 0 := continuousAt_id.prodMk sφ.continuousAt
  have cderivative : ContinuousAt (fun r:ℝ => fderiv ℝ K (r,φ r) (0,1)) 0 :=
    ((smoothK.contDiffAt.fderiv_right (m:=0) (by simp)).continuousAt.comp ccurve).clm_apply continuousAt_const
  have notzero : fderiv ℝ K (0,φ 0) (0,1)≠0 := by rwa [φzero]
  have γlim : Tendsto γ (𝓝 0) (𝓝 a) := γzero ▸ cγ.tendsto
  have near := (cderivative.eventually_ne notzero).and
    (γlim.eventually (critical.and analytic.eventually_analyticAt))
  obtain ⟨r,rpos,rr,good,rootr⟩ : ∃ r:ℝ,0<r ∧ r<R ∧
      (fderiv ℝ K (r,φ r) (0,1)≠0 ∧
        (f (γ r)=0 → fderiv ℝ f (γ r)=0) ∧ AnalyticAt ℝ f (γ r)) ∧ K (r,φ r)=0 := by
    obtain ⟨δ,δp,ball⟩ := Metric.mem_nhds_iff.mp (near.and roots)
    let r := min δ R/2
    have rpos : 0<r := by dsimp [r]; positivity
    have rd : r<δ := by dsimp [r]; have := min_le_left δ R; linarith
    have rr : r<R := by dsimp [r]; have := min_le_right δ R; linarith
    have data := ball (show r∈Metric.ball (0:ℝ) δ by simpa [Real.dist_eq,abs_of_pos rpos] using rd)
    exact ⟨r,rpos,rr,data.1,data.2⟩
  have formula (t:ℝ) : f (a+r•circleMap 0 1 t)=r^n*K (r,t) := by
    apply form r (circleMap 0 1 t)
    simpa [abs_of_pos rpos] using rr
  have vanishes : f (γ r)=0 := (formula (φ r)).trans (by rw [rootr,mul_zero])
  have dzero : HasDerivAt (fun t:ℝ => f (a+r•circleMap 0 1 t)) 0 (φ r) := by
    have derivf := good.2.2.differentiableAt.hasFDerivAt
    rw [good.2.1 vanishes] at derivf
    convert! derivf.comp_hasDerivAt (φ r)
      (((hasDerivAt_circleMap 0 1 (φ r)).const_smul r).const_add a) using 1
  have dK := (smoothK.differentiable (by norm_num) (r,φ r)).hasFDerivAt.comp_hasDerivAt (φ r)
    ((hasDerivAt_const (φ r) r).prodMk (hasDerivAt_id (φ r)))
  have dnonzero : HasDerivAt (fun t:ℝ => f (a+r•circleMap 0 1 t))
      (r^n*fderiv ℝ K (r,φ r) (0,1)) (φ r) := by
    simpa only [Function.comp_apply,formula] using dK.const_mul (r^n)
  exact (mul_ne_zero (pow_ne_zero n rpos.ne') good.1) (dzero.unique dnonzero).symm

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.analytic_drift_all_zeros_critical_rigid
