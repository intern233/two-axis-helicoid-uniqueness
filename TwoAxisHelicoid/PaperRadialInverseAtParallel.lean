import TwoAxisHelicoid.PaperParallelCurveHomology

/-! The normal derivative of an arbitrary crossing curve in the global collar
is nonzero exactly when its tangent crosses the given parallel curve. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology
open scoped Topology ContDiff Manifold

theorem spin_det_zero_real_multiple {U V : ℂ} (nz : U≠0) (e : crossingDeterminant U V=0) : ∃ k : ℝ,V=k • U := by
  change U.re*V.im-U.im*V.re=0 at e
  by_cases re : U.re=0
  · have im : U.im≠0 := fun h=>nz (Complex.ext re h)
    have vr : V.re=0 := by rw [re,zero_mul,zero_sub,neg_eq_zero] at e;exact (mul_eq_zero.mp e).resolve_left im
    refine ⟨V.im/U.im,?_⟩
    apply Complex.ext <;> simp [Complex.real_smul,Complex.mul_re,Complex.mul_im,re,vr,im]
  · refine ⟨V.re/U.re,?_⟩
    apply Complex.ext
    · simp [Complex.real_smul,Complex.mul_re,re]
    · simp only [Complex.real_smul,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
      field_simp
      linarith

theorem spin_transverse_iff_inverse_imag (L : ℂ ≃L[ℝ] ℂ) (V : ℂ) :
    (L.symm V).im≠0 ↔ crossingDeterminant (L 1) V≠0 := by
  constructor
  · intro nz det
    obtain ⟨k,eq⟩ := spin_det_zero_real_multiple (fun z=>one_ne_zero (L.injective (z.trans (map_zero L).symm))) det
    apply nz
    rw [eq,map_smul,L.symm_apply_apply]
    simp [Complex.real_smul]
  · intro nz zero
    have e : L.symm V = (L.symm V).re • (1:ℂ) := by apply Complex.ext <;> simp [Complex.real_smul,zero]
    have f := congrArg L e
    rw [L.apply_symm_apply,map_smul] at f
    apply nz
    rw [f]
    simp only [crossingDeterminant,Complex.real_smul,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,sub_zero]
    ring

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

theorem collar_radial_derivative_at_parallel {u : C(OrientationCircle,Y)} (K : SpinAnnularCollar u) (F : SpinThickMap Y)
    {δ : ℝ} (dp : 0<δ) (eq : ∀ p,K.chart p=F (p.1,δ*p.2)) (s : ℝ) (hs : s∈Icc (-1:ℝ) 1)
    (v : C(OrientationCircle,Y)) (sv : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) 1 (circleRealParameter v)) (r t : ℝ)
    (hit : K.parallel s hs (r:OrientationCircle)=v (t:OrientationCircle))
    (reg : spinCoordinateRegular (spinThickParameter F) ((r:ℂ)+((δ*s:ℝ):ℂ)*I)) :
    let c := chartAt ℂ (K.parallel s hs (r:OrientationCircle))
    let U := deriv (c ∘ circleRealParameter (K.parallel s hs)) r
    let V := deriv (c ∘ circleRealParameter v) t
    let rad := fun a : ℝ=>(K.chart.symm (v (a:OrientationCircle))).2
    DifferentiableAt ℝ rad t ∧ (deriv rad t≠0 ↔ crossingDeterminant U V≠0) := by
  intro c U V rad
  let B := spinThickParameter F
  let R := fun r : ℝ=>(r:ℂ)+((δ*s:ℝ):ℂ)*I
  let g := c ∘ B
  let Z := R r
  let f := circleRealParameter v
  let h := c ∘ f
  have common (x : ℝ) : B (R x)=K.parallel s hs (x:OrientationCircle) := (spinCollar_parallel_parameter K s F eq x).symm
  have gz : g Z=h t := congrArg c ((common r).trans hit)
  have mz : B Z∈c.source := common r ▸ mem_chart_source ℂ _
  obtain ⟨L,dG⟩ := reg.in_chart _ mz
  change HasStrictFDerivAt g (L:ℂ→L[ℝ]ℂ) Z at dG
  have line : HasDerivAt R 1 r := by simpa [R] using (Complex.ofRealCLM.hasDerivAt (x:=r)).add_const (((δ*s:ℝ):ℂ)*I)
  have one : L 1=U := by
    have o := (dG.hasFDerivAt.comp_hasDerivAt r line).deriv
    change deriv (g ∘ R) r=L 1 at o
    rw [show g ∘ R=c ∘ circleRealParameter (K.parallel s hs) from funext (fun x=>congrArg c (common x))] at o
    exact o.symm
  let inv := dG.localInverse g L Z
  let z := inv ∘ h
  have zt : z t=Z := by change inv (h t)=Z;rw [←gz];exact dG.eventually_left_inverse.self_of_nhds
  have mt : f t∈c.source := hit ▸ mem_chart_source ℂ _
  have sh : ContDiffAt ℝ 1 h t := (((smoothSurfaceChart_at _ mt).of_le (by simp)).comp t (sv t)).contDiffAt
  have dh : HasDerivAt h V t := (sh.differentiableAt (by simp)).hasDerivAt
  have di : HasFDerivAt inv (L.symm:ℂ→L[ℝ]ℂ) (h t) := gz ▸ dG.to_localInverse.hasFDerivAt
  have dz : HasDerivAt z (L.symm V) t := di.comp_hasDerivAt t dh
  let A := fun x : ℝ=>(((z x).re:OrientationCircle),(z x).im/δ)
  have az : A t=((r:OrientationCircle),s) := by simp [A,zt,Z,R,dp.ne']
  have ka : A t∈K.chart.source := az ▸ K.source ⟨mem_univ _,hs⟩
  have ac : ContinuousAt A t := ((QuotientAddGroup.continuous_mk.comp Complex.continuous_re).continuousAt.comp dz.continuousAt).prodMk
    ((Complex.continuous_im.continuousAt.comp dz.continuousAt).div_const _)
  have kt : (K.chart ∘ A) t∈c.source := by change K.chart (A t)∈c.source;rw [az];exact mem_chart_source ℂ _
  have kc : ContinuousAt (K.chart ∘ A) t := (K.chart.continuousAt ka).comp ac
  have corr : rad =ᶠ[𝓝 t] fun x=>(z x).im/δ := by
    filter_upwards [dh.continuousAt.eventually (gz ▸ dG.eventually_right_inverse),ac (K.chart.open_source.mem_nhds ka),
      kc (c.open_source.mem_nhds kt),f.continuous.continuousAt (c.open_source.mem_nhds mt)] with x right am cm vm
    have val : K.chart (A x)=f x := by
      apply c.injOn cm vm
      change c (K.chart (A x))=h x
      rw [eq]
      change c (F (((z x).re:OrientationCircle),δ*((z x).im/δ)))=h x
      rw [show δ*((z x).im/δ)=(z x).im by field_simp]
      exact right
    change (K.chart.symm (f x)).2=_
    rw [←val,K.chart.left_inv am]
  have dr := ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt t dz).div_const δ).congr_of_eventuallyEq corr
  refine ⟨dr.differentiableAt,?_⟩
  rw [dr.deriv]
  change (L.symm V).im/δ≠0 ↔ _
  rw [←one,←spin_transverse_iff_inverse_imag]
  exact ⟨fun n z=>n (by rw [z,zero_div]),fun n=>div_ne_zero n dp.ne'⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.collar_radial_derivative_at_parallel
