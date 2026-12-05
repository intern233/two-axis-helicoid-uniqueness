import TwoAxisHelicoid.PaperIdealCircleActionsCommute
import TwoAxisHelicoid.PaperInducedSchwarz
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Metric
open scoped Topology RealInnerProductSpace
/-- The four original real half-rays, with their actual spatial
parametrizations and the action of the two physical half turns. -/
theorem actual_two_axis_proper_parameter_rays
    {M:Set E3}(ax:x1Axis⊆M)(az:x3Axis⊆M)(f g:M≃ₜM)
    (xAct:∀x,WithLp.ofLp (f x:E3)=halfTurnX (WithLp.ofLp (x:E3)))
    (zAct:∀x,WithLp.ofLp (g x:E3)=halfTurnZ (WithLp.ofLp (x:E3))):
    ∃X Z:ℝ→M,Continuous X ∧ Continuous Z ∧
      (∀t,(X t:E3)=coordinateToEuclidean ![t,0,0]) ∧
      (∀t,(Z t:E3)=coordinateToEuclidean ![0,0,t]) ∧
      (∀t,f (X t)=X t ∧ g (X t)=X (-t) ∧ g (Z t)=Z t ∧ f (Z t)=Z (-t)) ∧
      Tendsto X atTop (cocompact M) ∧ Tendsto Z atTop (cocompact M) ∧
      Tendsto (fun t=>X (-t)) atTop (cocompact M) ∧ Tendsto (fun t=>Z (-t)) atTop (cocompact M) ∧
      (∀t:ℝ,t≠0→X t≠X (-t)):=by
  let X(t:ℝ):M:=⟨coordinateToEuclidean ![t,0,0],ax ⟨t,rfl⟩⟩
  let Z(t:ℝ):M:=⟨coordinateToEuclidean ![0,0,t],az ⟨t,rfl⟩⟩
  have smoothX:Continuous X:=by
    apply Continuous.subtype_mk
    exact coordinateToEuclidean.continuous.comp (continuous_pi fun i=>by fin_cases i <;> fun_prop)
  have smoothZ:Continuous Z:=by
    apply Continuous.subtype_mk
    exact coordinateToEuclidean.continuous.comp (continuous_pi fun i=>by fin_cases i <;> fun_prop)
  have fe(t:ℝ):f (X t)=X t ∧ g (X t)=X (-t) ∧ g (Z t)=Z t ∧ f (Z t)=Z (-t):=by
    refine ⟨Subtype.ext (WithLp.ofLp_injective _ ?_),Subtype.ext (WithLp.ofLp_injective _ ?_),
      Subtype.ext (WithLp.ofLp_injective _ ?_),Subtype.ext (WithLp.ofLp_injective _ ?_)⟩
    · rw [xAct];ext i;fin_cases i <;> simp [X,halfTurnX,coordinateToEuclidean]
    · rw [zAct];ext i;fin_cases i <;> simp [X,halfTurnZ,coordinateToEuclidean]
    · rw [zAct];ext i;fin_cases i <;> simp [Z,halfTurnZ,coordinateToEuclidean]
    · rw [xAct];ext i;fin_cases i <;> simp [Z,halfTurnX,coordinateToEuclidean]
  have proper(γ:ℝ→M)(i:Fin 3)(norm:∀t:ℝ,|(γ t:E3) i|=|t|):Tendsto γ atTop (cocompact M):=by
    apply hasBasis_cocompact.tendsto_right_iff.mpr
    intro K ck
    have ev:Continuous (fun x:M=>(x:E3) i):=(_root_.PiLp.continuous_apply 2 _ i).comp continuous_subtype_val
    obtain ⟨B,bound⟩:=(ck.image ev).isBounded.exists_norm_le
    filter_upwards [eventually_gt_atTop B,eventually_ge_atTop (0:ℝ)] with t tb tp
    intro k
    have h:=bound _ ⟨γ t,k,rfl⟩
    rw [Real.norm_eq_abs,norm,abs_of_nonneg tp] at h
    exact tb.not_ge h
  refine ⟨X,Z,smoothX,smoothZ,fun _=>rfl,fun _=>rfl,fe,proper X 0 (fun _=>rfl),
    proper Z 2 (fun _=>rfl),proper _ 0 (fun t=>abs_neg t),
    proper _ 2 (fun t=>abs_neg t),?_⟩
  intro t nt eq
  have val:=congrArg (fun x:M=>(x:E3) 0) eq
  change t= -t at val
  exact nt (by linarith)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.actual_two_axis_proper_parameter_rays

