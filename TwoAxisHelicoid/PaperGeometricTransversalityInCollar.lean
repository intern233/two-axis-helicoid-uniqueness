import TwoAxisHelicoid.PaperEverySmoothEmbeddedCircleCollar
import TwoAxisHelicoid.PaperCollaredCurveSingularIntersection
import TwoAxisHelicoid.PaperTransverseEmbeddedPairValues

/-! Genuine transversality of the two chart tangents implies nonzero derivative
of the normal coordinate in the constructed global collar. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology
open scoped Topology ContDiff Manifold
variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

private theorem transverse_vector_inverse_imag_ne (L : ℂ ≃L[ℝ] ℂ) {U V : ℂ} (one : L 1=U)
    (trans : crossingDeterminant U V≠0) : (L.symm V).im≠0 := by
  let w := L.symm V
  intro z
  have wr : w=w.re • (1:ℂ) := by apply Complex.ext <;> simp [Complex.real_smul,w,z]
  have eq : V=w.re • U := by
    calc
      V = L w := (L.apply_symm_apply _).symm
      _ = L (w.re • (1:ℂ)) := congrArg L wr
      _ = _ := by rw [map_smul,one]
  apply trans
  rw [eq]
  simp only [crossingDeterminant,Complex.real_smul,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero]
  ring

omit [T2Space Y] in
theorem SpinNormalThickening.collar_transverse {u : RegularSpinCurve Y} {F : SpinThickMap Y} {a : OrientationCircle→ℝ}
    (hF : SpinNormalThickening u F a) (positive : ∀ q,0<a q) (K : SpinAnnularCollar u.map) {δ : ℝ} (dpos : 0<δ)
    (equation : ∀ p,K.chart p=F (p.1,δ*p.2)) (v : C(OrientationCircle,Y))
    (sv : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) 1 (circleRealParameter v))
    (tr : spinCurvesMutuallyTransverse u.map v) : K.transverseCircle v := by
  intro x inrange
  obtain ⟨q,hit⟩ := inrange
  obtain ⟨r,rfl⟩ := QuotientAddGroup.mk_surjective q
  let b := u.map (r:OrientationCircle)
  let c := chartAt ℂ b
  let g := c ∘ spinThickParameter F
  let f := circleRealParameter v
  let h := c ∘ f
  let U := deriv (c ∘ circleRealParameter u.map) r
  let V := deriv h x
  have fx : f x=b := hit.symm
  have cen (t : ℝ) : spinThickParameter F (t:ℂ)=u.map (t:OrientationCircle) := by
    simpa [spinThickParameter] using hF.center (t:OrientationCircle)
  have eqg : g (r:ℂ)=h x := by change c (spinThickParameter F (r:ℂ))=c (f x);rw [cen,fx]
  obtain ⟨L,dG⟩ := spin_normal_thickening_has_inv_derivative u hF r (positive _)
  change HasStrictFDerivAt g (L:ℂ→L[ℝ]ℂ) (r:ℂ) at dG
  have one : L 1=U := by
    have cder := (dG.hasFDerivAt.comp_hasDerivAt r Complex.ofRealCLM.hasDerivAt).deriv
    change deriv (g ∘ Complex.ofReal) r=L 1 at cder
    rw [show g ∘ Complex.ofReal=c ∘ circleRealParameter u.map from funext (fun t=>congrArg c (cen t))] at cder
    exact cder.symm
  have neq : (L.symm V).im≠0 := transverse_vector_inverse_imag_ne L one (tr r x hit)
  let inv := dG.localInverse g L (r:ℂ)
  let z := inv ∘ h
  have zx : z x=(r:ℂ) := by
    change inv (h x)=(r:ℂ)
    rw [←eqg]
    exact dG.eventually_left_inverse.self_of_nhds
  have xm : f x∈c.source := fx ▸ mem_chart_source ℂ _
  have sm : ContDiffAt ℝ 1 h x := (((smoothSurfaceChart_at b xm).of_le (by simp)).comp x (sv x)).contDiffAt
  have dh : HasDerivAt h V x := (sm.differentiableAt (by simp)).hasDerivAt
  have di : HasFDerivAt inv (L.symm:ℂ→L[ℝ]ℂ) (h x) := eqg ▸ dG.to_localInverse.hasFDerivAt
  have dz : HasDerivAt z (L.symm V) x := di.comp_hasDerivAt x dh
  let A := fun s : ℝ=>(((z s).re:OrientationCircle),(z s).im/δ)
  have az : A x=((r:OrientationCircle),0) := by simp [A,zx]
  have ka : A x∈K.chart.source := az ▸ K.source ⟨mem_univ _,by norm_num⟩
  have ac : ContinuousAt A x := by
    exact ((QuotientAddGroup.continuous_mk.comp Complex.continuous_re).continuousAt.comp dz.continuousAt).prodMk
      ((Complex.continuous_im.continuousAt.comp dz.continuousAt).div_const _)
  have Kx : K.chart (A x)=b := az ▸ K.center _
  have rc : ContinuousAt (K.chart ∘ A) x := (K.chart.continuousAt ka).comp ac
  have kin : (K.chart ∘ A) x∈c.source := by change K.chart (A x)∈c.source;rw [Kx];exact mem_chart_source ℂ _
  have dc := (dh.continuousAt.eventually (eqg ▸ dG.eventually_right_inverse))
  have coords : (fun s=>(K.chart.symm (f s)).2) =ᶠ[𝓝 x] fun s=>(z s).im/δ := by
    filter_upwards [dc,ac (K.chart.open_source.mem_nhds ka),rc (c.open_source.mem_nhds kin),
      f.continuous.continuousAt (c.open_source.mem_nhds xm)] with s es am cm vm
    have value : K.chart (A s)=f s := by
      apply c.injOn cm vm
      change c (K.chart (A s))=c (f s)
      rw [equation]
      change c (F (((z s).re:OrientationCircle),δ*((z s).im/δ)))=h s
      rw [show δ*((z s).im/δ)=(z s).im by field_simp]
      exact es
    rw [←value,K.chart.left_inv am]
  refine ⟨(L.symm V).im/δ,div_ne_zero neq dpos.ne',?_⟩
  exact ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt x dz).div_const δ).congr_of_eventuallyEq coords

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinNormalThickening.collar_transverse
