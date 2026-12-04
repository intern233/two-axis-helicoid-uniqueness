import TwoAxisHelicoid.PaperSpinCriticalFiberLocalization
import TwoAxisHelicoid.PaperSpinSaddleCoordinateWeight
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology Bundle Metric Filter
open scoped Topology ContDiff Manifold BigOperators
variable {Y:Type} [TopologicalSpace Y] [T2Space Y] [Nonempty Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
def spinSaddleResolvedFiber (f:Y→ℝ) (h:ℝ) (c:PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Y ℂ ∞)
    (a e:ℝ) (i:Bool):Set Y :=
  {x | (x∉c.source ∧ f x=h) ∨ (x∈c.source ∧
    (if i then (c x).re=spinSaddleGraph a e (c x).im ∨ (c x).re= -spinSaddleGraph a e (c x).im
    else (c x).im=spinSaddleGraph a e (c x).re ∨ (c x).im= -spinSaddleGraph a e (c x).re))}

variable (E : Y → Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
    [∀ b,Module ℝ (E b)] [∀ b,IsScalarTower ℝ ℂ (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y:=Y)) (sq : IsSurfaceSpinSquare E μ)

theorem spin_saddle_resolutions_reproduce_actual_fibers {f:Y→ℝ} (sf:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ) ∞ f)
    {h s η a R:ℝ} (positive:0<η) (compact:IsCompact (f ⁻¹' Icc (h-η) (h+η)))
    (c:PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Y ℂ ∞) {p:Y} (pc:p∈c.source) (center:c p=0)
    (disk:c.target=ball 0 R) (ss:s*s=1) (ap:0<a) (small:7*a<R)
    (model:∀x∈c.source,f x=h+s*((c x).re^2-(c x).im^2))
    (regular:∀y,f y∈Icc (h-η) (h+η)→y≠p→spinSurfaceRegularAt f y) :
    ∃ δ:ℝ,0<δ ∧ ∀e∈Ioo 0 δ,∀z:ZMod 2,
      (spinRealizedOn E μ sq (spinSaddleResolvedFiber f h c a e true) z ↔ spinRealizedOn E μ sq (f ⁻¹' {h+s*e}) z) ∧
      (spinRealizedOn E μ sq (spinSaddleResolvedFiber f h c a e false) z ↔ spinRealizedOn E μ sq (f ⁻¹' {h-s*e}) z) := by
  have sign : s=1 ∨ s= -1 := by
    have zz:(s-1)*(s+1)=0 := by nlinarith
    rcases mul_eq_zero.mp zz with z|z
    · left;linarith
    · right;linarith
  have as1:|s|=1 := by rcases sign with rfl|rfl <;> norm_num
  have nz:s≠0 := by intro eq;rw [eq,zero_mul] at ss;exact zero_ne_one ss
  obtain ⟨w,sw,bw,pw,iw,ow⟩:=spin_actual_saddle_weight c disk ap small pc center true
  obtain ⟨v,sv,bv,pv,iv,ov⟩:=spin_actual_saddle_weight c disk ap small pc center false
  obtain ⟨d,dp,plus⟩:=spin_critical_fiber_localization E μ sq sf sw bw positive compact pw regular
  obtain ⟨k,kp,minus⟩:=spin_critical_fiber_localization E μ sq sf sv bv positive compact pv regular
  refine ⟨min (min d k) (a^2),lt_min (lt_min dp kp) (sq_pos_of_pos ap),?_⟩
  intro e he z
  obtain ⟨ed,ek⟩:=lt_min_iff.mp (lt_min_iff.mp he.2).1
  have ea: e≤a^2 := (lt_min_iff.mp he.2).2.le
  have absS:|s*e|=e := by rw [abs_mul,as1,abs_of_pos he.1,one_mul]
  have P:=plus (s*e) (by rwa [absS]) z
  have M:=minus (-(s*e)) (by rwa [abs_neg,absS]) z
  rw [←sub_eq_add_neg] at M
  constructor
  · convert P using 2
    ext x
    by_cases xs:x∈c.source
    · simp only [spinSaddleResolvedFiber,mem_ofPred_eq,xs,not_true_eq_false,false_and,false_or,true_and,ite_true]
      rw [←spinSaddleGraph_level ap he.1 ea,model x xs,iw x xs]
      change _ ↔ h+s*((c x).re^2-(c x).im^2)=h+(spinSaddleBump a (c x).im*spinSaddleBump (3*a) (c x).re)*(s*e)
      rw [add_right_inj,show (spinSaddleBump a (c x).im*spinSaddleBump (3*a) (c x).re)*(s*e)=s*(e*(spinSaddleBump a (c x).im*spinSaddleBump (3*a) (c x).re)) by ring]
      exact (mul_right_inj' nz).symm
    · simp [spinSaddleResolvedFiber,xs,ow x xs]
  · convert M using 2
    ext x
    by_cases xs:x∈c.source
    · simp only [spinSaddleResolvedFiber,mem_ofPred_eq,xs,not_true_eq_false,false_and,false_or,true_and,Bool.false_eq_true,ite_false]
      rw [←spinSaddleGraph_level ap he.1 ea,model x xs,iv x xs]
      change _ ↔ h+s*((c x).re^2-(c x).im^2)=h+(spinSaddleBump a (c x).re*spinSaddleBump (3*a) (c x).im)* -(s*e)
      rw [add_right_inj,show s*((c x).re^2-(c x).im^2)=(-s)*((c x).im^2-(c x).re^2) by ring,
        show (spinSaddleBump a (c x).re*spinSaddleBump (3*a) (c x).im)* -(s*e)=(-s)*(e*(spinSaddleBump a (c x).re*spinSaddleBump (3*a) (c x).im)) by ring]
      exact (mul_right_inj' (neg_ne_zero.mpr nz)).symm
    · simp [spinSaddleResolvedFiber,xs,ov x xs]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_saddle_resolutions_reproduce_actual_fibers
