import TwoAxisHelicoid.PaperOriginalSpinDualCocycle
import TwoAxisHelicoid.PaperPolarizedSpinSections

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Bundle Complex
open scoped Topology Manifold ContDiff

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
variable (E : Y → Type*) [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
variable (μ : TotalSpace ℂ E → SurfaceCotangentTotal (Y:=Y))

def spinDbarFrameSquare (p : Y) : ℂ → ℂ :=
  nativePunctureFormCoefficient (fun y=>nativeSpinSquareFiber E μ y (bundleUnitFrame E p y)) (chartAt ℂ p)

omit [IsManifold 𝓘(ℂ) ω Y] in
theorem spinFrameUnit_rep (s : ∀ x,E x) (p y : Y) (hp : y∈spinLocalChartDomain E p) :
    s y=bundleSectionLocalCoefficient E s p p (chartAt ℂ p y) • bundleUnitFrame E p y := by
  let A := (trivializationAt ℂ E p).linearEquivAt ℂ y hp.2
  unfold bundleSectionLocalCoefficient
  rw [(chartAt ℂ p).left_inv hp.1]
  change s y = A (s y) • A.symm 1
  apply A.injective
  rw [map_smul,A.apply_symm_apply]
  exact (mul_one _).symm

private theorem spin_chart_unit (p y : Y) (hp : y∈(chartAt ℂ p).source) :
    mfderiv 𝓘(ℂ) 𝓘(ℂ) (chartAt ℂ p) y (mfderiv 𝓘(ℂ) 𝓘(ℂ) (chartAt ℂ p).symm (chartAt ℂ p y) (1:ℂ))=(1:ℂ) := by
  let c := chartAt ℂ p
  have hd := IsManifold.chart_mem_maximalAtlas (I:=𝓘(ℂ)) (n:=ω) p
  have target := c.map_source hp
  have eq := mfderiv_comp_apply (c y) ((contMDiffAt_of_mem_maximalAtlas hd (c.map_target target)).mdifferentiableAt (by simp))
    ((contMDiffAt_symm_of_mem_maximalAtlas hd target).mdifferentiableAt (by simp)) (1:ℂ)
  have same : (c ∘ c.symm : ℂ → ℂ) =ᶠ[𝓝 (c y)] id :=
    by filter_upwards [c.open_target.mem_nhds target] with w hw using c.right_inv hw
  rw [mfderiv_eq_fderiv,same.fderiv_eq (𝕜:=ℂ),fderiv_id] at eq
  rw [c.left_inv hp] at eq
  exact eq.symm

variable (sq : ∀ y (a : ℂ) (v : E y), nativeSpinSquareFiber E μ y (a • v) = a^2 • nativeSpinSquareFiber E μ y v)
  (base : ∀ x,(μ x).1=x.1) (onto : Surjective μ)

include sq base onto in
theorem spinDbarFrameSquare_nonzero (p y : Y) (hp : y∈spinLocalChartDomain E p) :
    spinDbarFrameSquare E μ p (chartAt ℂ p y) ≠ 0 := by
  let c := chartAt ℂ p
  let v := mfderiv 𝓘(ℂ) 𝓘(ℂ) c y
  obtain ⟨⟨x,s⟩,eq⟩ := onto ⟨y,v⟩
  have same : x=y := (base ⟨x,s⟩).symm.trans (congrArg TotalSpace.proj eq)
  subst x
  have val : nativeSpinSquareFiber E μ y s=v := congrArg (fun w : SurfaceCotangentTotal (Y:=Y)=>(show ℂ →L[ℂ] ℂ from w.2)) eq
  let A := (trivializationAt ℂ E p).linearEquivAt ℂ y hp.2
  have es : s = A s • bundleUnitFrame E p y := by
    apply A.injective
    rw [map_smul]
    change A s=A s*A (A.symm 1)
    rw [A.apply_symm_apply,mul_one]
  have scale : nativeSpinSquareFiber E μ y s=(A s)^2 • nativeSpinSquareFiber E μ y (bundleUnitFrame E p y) :=
    (congrArg (nativeSpinSquareFiber E μ y) es).trans (sq _ _ _)
  have one := spin_chart_unit p y hp.1
  intro zero
  unfold spinDbarFrameSquare nativePunctureFormCoefficient at zero
  rw [c.left_inv hp.1] at zero
  have eq' := congrArg (fun T : ℂ →L[ℂ] ℂ=>T (mfderiv 𝓘(ℂ) 𝓘(ℂ) c.symm (c y) (1:ℂ))) (val.symm.trans scale)
  change v (mfderiv 𝓘(ℂ) 𝓘(ℂ) c.symm (c y) (1:ℂ))=(A s)^2 * _ at eq'
  have zval := (congrArg (fun x : ℂ=>(A s)^2*x) zero).trans (mul_zero _) 
  exact (one_ne_zero : (1:ℂ)≠0) (one.symm.trans (eq'.trans zval))

include sq in
theorem spinDbarFrameSquare_transition (p q y : Y) (hp : y∈spinLocalChartDomain E p) (hq : y∈spinLocalChartDomain E q) :
    spinDbarFrameSquare E μ q (chartAt ℂ q y) * deriv ((chartAt ℂ p).symm.trans (chartAt ℂ q)) (chartAt ℂ p y) =
      (bundleSectionLocalCoefficient E (bundleUnitFrame E q) p p (chartAt ℂ p y))^2*spinDbarFrameSquare E μ p (chartAt ℂ p y) := by
  let c := chartAt ℂ p
  let d := chartAt ℂ q
  let a := bundleSectionLocalCoefficient E (bundleUnitFrame E q) p p (c y)
  let η := fun x=>nativeSpinSquareFiber E μ x (bundleUnitFrame E q x)
  have law := nativePunctureFormCoefficient_change η c d
    (IsManifold.chart_mem_maximalAtlas (I:=𝓘(ℂ)) (n:=ω) p) (IsManifold.chart_mem_maximalAtlas (I:=𝓘(ℂ)) (n:=ω) q)
    (c y) (planeChart_transition_source hp.1 hq.1)
  rw [show (c.symm.trans d) (c y)=d y from congrArg d (c.left_inv hp.1)] at law
  change nativePunctureFormCoefficient η d (d y)*_=_
  rw [←law]
  unfold nativePunctureFormCoefficient spinDbarFrameSquare
  simp only [nativePunctureFormCoefficient,c.left_inv hp.1]
  change nativeSpinSquareFiber E μ y (bundleUnitFrame E q y) _ = a^2*_ 
  rw [spinFrameUnit_rep E (bundleUnitFrame E q) p y hp,sq,(chartAt ℂ p).left_inv hp.1]
  rfl

variable [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)]

include base in
theorem spinDbarFrameSquare_analytic
    (crit : ∀ (s : ∀ y,E y) (q : Y), (∀ᶠ x in 𝓝 q,ContinuousAt (fun b=>(⟨b,s b⟩ : TotalSpace ℂ E)) x) →
      (ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω (fun b=>(⟨b,s b⟩ : TotalSpace ℂ E)) q ↔
       ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ,ℂ →L[ℂ] ℂ)) ω (fun b=>μ ⟨b,s b⟩) q))
    (p y : Y) (hy : y∈spinLocalChartDomain E p) :
    AnalyticAt ℂ (spinDbarFrameSquare E μ p) (chartAt ℂ p y) := by
  let c := chartAt ℂ p
  let s := bundleUnitFrame E p
  let e := trivializationAt ℂ E p
  have right : ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ,ℂ →L[ℂ] ℂ)) ω (fun b=>μ ⟨b,s b⟩) y :=
    (crit s y (by filter_upwards [e.open_baseSet.mem_nhds hy.2] with x hx using (bundleUnitFrame_holomorphic E p x hx).continuousAt)).1
      (bundleUnitFrame_holomorphic E p y hy.2)
  apply nativePunctureFormCoefficient_analyticAt _ c (IsManifold.chart_mem_maximalAtlas (I:=𝓘(ℂ)) (n:=ω) p) (c y) (c.map_source hy.1)
  rw [c.left_inv hy.1]
  apply right.congr_of_eventuallyEq
  filter_upwards [] with x
  apply TotalSpace.ext
  · exact (base ⟨x,s x⟩).symm
  · rfl

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinDbarFrameSquare_nonzero
#print axioms TwoAxisHelicoid.Paper.spinDbarFrameSquare_transition
#print axioms TwoAxisHelicoid.Paper.spinDbarFrameSquare_analytic
