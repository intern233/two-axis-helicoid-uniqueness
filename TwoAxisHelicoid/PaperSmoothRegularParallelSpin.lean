import TwoAxisHelicoid.PaperUniformSmoothNormalBand
import TwoAxisHelicoid.PaperReleaseTangentRegularDeformation
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! All parallels in a full smooth collar preserve the actual spin value:
there is a genuine jointly smooth deformation with nonzero tangent all
along it, including the two endpoints. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle CollarDeformation
open scoped Topology ContDiff Manifold BigOperators
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
variable {u : SpinEmbeddedCircle Y} {K : SpinAnnularCollar u.curve.map}

theorem SpinFullNormalCollar.parallel_smooth_regular (h : SpinFullNormalCollar u K) {s : ℝ} (m : s∈Icc (-1:ℝ) 1) :
    ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter (K.parallel s m)) ∧ ∀ t : ℝ,surfaceCurveVelocity (K.parallel s m) t≠0 := by
  obtain ⟨F,a,δ,_,_,dp,eq,band⟩ := h
  let R := fun r : ℝ=>(r:ℂ)+((δ*s:ℝ):ℂ)*I
  let B := spinThickParameter F
  have same : ⇑(circleRealParameter (K.parallel s m))=B ∘ R := funext (spinCollar_parallel_parameter K s F eq)
  have sr : ContDiff ℝ ∞ R := Complex.ofRealCLM.contDiff.add contDiff_const
  have inBand (r : ℝ) : |(R r).im|≤δ := by
    simp only [R,Complex.add_im,Complex.ofReal_im,Complex.mul_I_im,Complex.ofReal_re,zero_add,abs_mul,abs_of_pos dp]
    simpa using mul_le_mul_of_nonneg_left (abs_le.mpr m) dp.le
  refine ⟨fun t=>?_,fun t=>?_⟩
  · rw [same]
    exact (band (R t) (inBand t)).1.comp t sr.contMDiff.contMDiffAt
  · let v := K.parallel s m
    let c := chartAt ℂ (v (t:OrientationCircle))
    have yt : B (R t)=v (t:OrientationCircle) := (congrFun same t).symm
    have inside : B (R t)∈c.source := by rw [yt];exact mem_chart_source ℂ _
    obtain ⟨L,dl⟩ := (band (R t) (inBand t)).2.in_chart _ inside
    have line : HasDerivAt R 1 t := by simpa [R] using (Complex.ofRealCLM.hasDerivAt (x:=t)).add_const (((δ*s:ℝ):ℂ)*I)
    have der : HasDerivAt (c ∘ circleRealParameter v) (L 1) t := by
      rw [same]
      exact dl.hasFDerivAt.comp_hasDerivAt t line
    change deriv (c ∘ circleRealParameter v) t≠0
    rw [der.deriv]
    exact fun zero=>one_ne_zero (L.injective (zero.trans (map_zero L).symm))

def SpinFullNormalCollar.circle (h : SpinFullNormalCollar u K) (s : ℝ) (m : s∈Icc (-1:ℝ) 1) : SpinEmbeddedCircle Y :=
  let good := h.parallel_smooth_regular m
  ⟨⟨K.parallel s m,good.1.of_le (by simp),good.2⟩,good.1,K.parallel_injective s m⟩

theorem SpinFullNormalCollar.parallel_h1 (h : SpinFullNormalCollar u K) (s : ℝ) (m : s∈Icc (-1:ℝ) 1) :
    (h.circle s m).homology=u.homology := (geometricCircleHomologyClass_of_free_homotopy (K.parallel_homotopic s m)).symm

variable (E : Y → Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
    [∀ b,Module ℝ (E b)] [∀ b,IsScalarTower ℝ ℂ (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y:=Y)) (hμ : IsSurfaceSpinSquare E μ)

theorem SpinFullNormalCollar.parallel_spin (h : SpinFullNormalCollar u K) {s : ℝ} (m : s∈Icc (-1:ℝ) 1) :
    (h.circle s m).curve.spinValue E μ hμ=u.curve.spinValue E μ hμ := by
  obtain ⟨F,a,δ,old,pos,dp,eq,band⟩ := h
  let rad := fun r : ℝ=>s*Real.smoothTransition r
  have rsm : ContDiff ℝ ∞ rad := contDiff_const.mul Real.smoothTransition.contDiff
  have mr (r : ℝ) : rad r∈Icc (-1:ℝ) 1 := by
    apply abs_le.mp
    change |s*Real.smoothTransition r|≤1
    rw [abs_mul,abs_of_nonneg (Real.smoothTransition.nonneg r)]
    exact (mul_le_mul_of_nonneg_right (abs_le.mpr m) (Real.smoothTransition.nonneg r)).trans (by simpa using Real.smoothTransition.le_one r)
  let G : C(ℝ × OrientationCircle,Y) := ⟨fun p=>K.chart (p.2,rad p.1),K.chart.continuousOn.comp_continuous
    (continuous_snd.prodMk (rsm.continuous.comp continuous_fst)) (fun p=>K.source ⟨mem_univ _,mr p.1⟩)⟩
  let R := fun p : ℝ×ℝ=>(p.2:ℂ)+((δ*rad p.1:ℝ):ℂ)*I
  have rr : ContDiff ℝ 1 R := (Complex.ofRealCLM.contDiff.comp contDiff_snd).add
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul ((rsm.of_le (by simp)).comp contDiff_fst))).mul contDiff_const)
  have cG : smoothSpinFamily G := by
    intro p
    have e : (fun x : ℝ×ℝ=>G (x.1,(x.2:OrientationCircle)))=spinThickParameter F ∘ R := by
      funext x
      exact spinCollar_parallel_parameter K (rad x.1) F eq x.2
    rw [e]
    have im : |(R p).im|≤δ := by
      simp only [R,Complex.add_im,Complex.ofReal_im,Complex.mul_I_im,Complex.ofReal_re,zero_add,abs_mul,abs_of_pos dp]
      simpa using mul_le_mul_of_nonneg_left (abs_le.mpr (mr p.1)) dp.le
    exact ((band (R p) im).1.of_le (by simp)).comp p rr.contMDiff.contMDiffAt
  have full : SpinFullNormalCollar u K := ⟨F,a,δ,by assumption,by assumption,dp,eq,band⟩
  have regular (r : unitInterval) (t : ℝ) : surfaceCurveVelocity (spinHomotopySlice G r.1) t≠0 :=
    (full.parallel_smooth_regular (mr r.1)).2 t
  have preserve := surfaceCurveSpinValue_regular_homotopy E μ hμ G cG regular
  have left : spinHomotopySlice G (0:unitInterval).1=u.curve.map := by
    ext1 q
    change K.chart (q,s*Real.smoothTransition 0)=_
    rw [Real.smoothTransition.zero,mul_zero,K.center]
  have right : spinHomotopySlice G (1:unitInterval).1=K.parallel s m := by
    ext1 q
    change K.chart (q,s*Real.smoothTransition 1)=K.chart (q,s)
    rw [Real.smoothTransition.one,mul_one]
  simp only [left,right] at preserve
  exact preserve.symm

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinFullNormalCollar.parallel_spin
