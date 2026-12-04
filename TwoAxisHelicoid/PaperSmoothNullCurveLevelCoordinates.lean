import TwoAxisHelicoid.PaperNullMulticurveCompactSides
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! A lift of a signed collar cut has a genuine noncritical smooth defining
function at every central point in the original smooth surface atlas. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology
open scoped Topology ContDiff Manifold BigOperators
variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

def SpinPositiveNormalCollar (u : SpinEmbeddedCircle Y) (K : SpinAnnularCollar u.curve.map) : Prop :=
  ∃ (F : SpinThickMap Y) (a : OrientationCircle→ℝ) (δ : ℝ),SpinNormalThickening u.curve F a ∧
    (∀ q,0<a q) ∧ 0<δ ∧ ∀ p,K.chart p=F (p.1,δ*p.2)

theorem embedded_multicurve_has_disjoint_positive_collars (gen : spinEmbeddedCirclesGenerate Y)
    {J : Type} [Finite J] (u : J→SpinEmbeddedCircle Y) (apart : Pairwise (fun i j=>Disjoint (range (u i).curve.map) (range (u j).curve.map))) :
    ∃ K : (i : J)→SpinAnnularCollar (u i).curve.map,Pairwise (fun i j=>Disjoint (K i).closedBand (K j).closedBand) ∧
      (∀ i,spinCutCharacter (K i).cut=(u i).dual) ∧ ∀ i,SpinPositiveNormalCollar (u i) (K i) := by
  obtain ⟨W,op,inside,sep⟩ := finite_disjoint_compacts_have_disjoint_opens _ (fun i=>isCompact_range (u i).curve.map.continuous) apart
  have one (i : J) : ∃ L : SpinAnnularCollar (u i).curve.map,L.closedBand⊆W i ∧ SpinPositiveNormalCollar (u i) L := by
    obtain ⟨K,F,a,δ,h,pos,dp,eq⟩ := smooth_embedded_circle_has_annular_collar (u i).curve (u i).smooth (u i).injective
    obtain ⟨L,d,dl,scaled,band⟩ := K.shrink_into_open (W i) (op i) (inside i)
    refine ⟨L,band,F,a,δ*d,h,pos,mul_pos dp dl,fun p=>?_⟩
    rw [scaled,eq]
    simp only [mul_assoc]
  choose K inc positive using one
  refine ⟨K,fun i j d=>(sep d).mono (inc i) (inc j),fun i=>?_,positive⟩
  obtain ⟨F,a,δ,h,pos,dp,eq⟩ := positive i
  exact spinNormalCollar_character gen (u i) (K i) F h pos dp eq

omit [T2Space Y] in
theorem SpinPositiveNormalCollar.regular_level {u : SpinEmbeddedCircle Y} {K : SpinAnnularCollar u.curve.map}
    (positive : SpinPositiveNormalCollar u K) (f : C(Y,ℝ)) {e : ℝ} (en : e≠0)
    (normal : ∀ (q : OrientationCircle) (r : ℝ),r∈Icc (-1:ℝ) 1 → f (K.chart (q,r))=e*Real.sin (Real.pi*r/2))
    (q : OrientationCircle) :
    let y := u.curve.map q
    let c := chartAt ℂ y
    ContDiffAt ℝ ∞ (f ∘ c.symm) (c y) ∧ fderiv ℝ (f ∘ c.symm) (c y)≠0 := by
  obtain ⟨F,a,δ,h,pa,dp,eq⟩ := positive
  obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective q
  intro y c
  let B := spinThickParameter F
  let z : ℂ := (t:ℂ)
  let g := c ∘ B
  let S := f ∘ c.symm
  let k := e*(Real.pi/(2*δ))
  have kn : k≠0 := mul_ne_zero en (div_ne_zero Real.pi_ne_zero (mul_ne_zero (by norm_num) dp.ne'))
  let N := fun w : ℂ=>e*Real.sin ((Real.pi/(2*δ))*w.im)
  have img : B z=y := by simpa [B,z,spinThickParameter] using h.center (t:OrientationCircle)
  have src : B z∈c.source := img ▸ mem_chart_source ℂ y
  have gz : g z=c y := congrArg c img
  have smoothG : ContDiffAt ℝ ∞ g z := ((smoothSurfaceChart_at y src).comp z (h.smooth t)).contDiffAt
  obtain ⟨L,ld⟩ := spin_normal_thickening_has_inv_derivative u.curve h t (pa _)
  change HasStrictFDerivAt g (L:ℂ→L[ℝ]ℂ) z at ld
  have smoothN : ContDiff ℝ ∞ N := contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul Complex.imCLM.contDiff))
  have radial (w : ℂ) : K.chart ((w.re:OrientationCircle),w.im/δ)=B w := by
    rw [eq]
    change F ((w.re:OrientationCircle),δ*(w.im/δ))=F ((w.re:OrientationCircle),w.im)
    rw [show δ*(w.im/δ)=w.im from by field_simp]
  have inBand : ∀ᶠ w in 𝓝 z,w.im/δ∈Ioo (-1:ℝ) 1 := (Complex.continuous_im.div_const δ).continuousAt
    (isOpen_Ioo.mem_nhds (by simp [z]))
  have corr : S ∘ g =ᶠ[𝓝 z] N := by
    filter_upwards [(h.smooth t).continuousAt (c.open_source.mem_nhds src),inBand] with w wm band
    change f (c.symm (c (B w)))=_
    rw [c.left_inv wm]
    change f (B w)=N w
    rw [←radial w,normal _ _ ⟨band.1.le,band.2.le⟩]
    dsimp [N]
    congr 2
    ring
  have sn : ContDiffAt ℝ ∞ (S ∘ g) z := smoothN.contDiffAt.congr_of_eventuallyEq corr
  let v := smoothG.localInverse ld.hasFDerivAt (by simp)
  have smoothV : ContDiffAt ℝ ∞ v (g z) := smoothG.to_localInverse ld.hasFDerivAt (by simp)
  have vg : v (g z)=z := smoothG.localInverse_apply_image ld.hasFDerivAt (by simp)
  have back : ∀ᶠ w in 𝓝 (g z),g (v w)=w := (smoothG.hasStrictFDerivAt' ld.hasFDerivAt (by simp)).eventually_right_inverse
  have sSmooth : ContDiffAt ℝ ∞ S (g z) :=
    ((vg ▸ sn).comp (g z) smoothV).congr_of_eventuallyEq (back.mono (fun w hw=>congrArg S hw.symm))
  rw [←gz]
  refine ⟨sSmooth,?_⟩
  let Q : ℂ→L[ℝ]ℝ := k • Complex.imCLM
  have dN : HasFDerivAt N Q z := by
    have im : HasFDerivAt (fun w : ℂ=>w.im) Complex.imCLM z := Complex.imCLM.hasFDerivAt
    have scale := im.const_smul (Real.pi/(2*δ))
    have deriv := (scale.sin).const_smul e
    simpa [Q,k,z,N,smul_smul,Pi.smul_def,smul_eq_mul] using deriv
  intro zero
  have df := (sSmooth.differentiableAt (by simp)).hasFDerivAt
  change HasFDerivAt S (fderiv ℝ S (g z)) (g z) at df
  rw [zero] at df
  have van := ((df.comp z ld.hasFDerivAt).congr_of_eventuallyEq corr.symm).unique dN
  have val := congrArg (fun A : ℂ→L[ℝ]ℝ=>A Complex.I) van
  exact kn (by simpa [Q] using val.symm)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinPositiveNormalCollar.regular_level
