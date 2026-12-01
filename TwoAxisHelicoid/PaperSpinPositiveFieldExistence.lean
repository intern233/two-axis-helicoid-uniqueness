import TwoAxisHelicoid.PaperIntrinsicTorusSpin

/-! An actual positive lifting direction exists along every continuous
closed torus loop for every actual spin line. Its direction is explicitly
an integer-turning exponential; no lifting vector field is assumed. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Topology Bundle
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1700000
variable (L : PeriodPair) (E : PeriodTorus L → Type*)
  [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
variable (μ : Bundle.TotalSpace ℂ E → TorusCotangentTotal L) (hμ : Continuous μ)
  (hbase : ∀ v : Bundle.TotalSpace ℂ E,(μ v).1=v.1)
  (hhom : ∀ (b : PeriodTorus L) (a : ℂ) (v : E b),
    (show ℂ →L[ℂ] ℂ from (μ ⟨b,a • v⟩).2)=a^2 • (show ℂ →L[ℂ] ℂ from (μ ⟨b,v⟩).2))
  (hsurj : Function.Surjective μ)


include hμ hbase hhom hsurj in
theorem actualSpin_exists_positive_direction
    (z : ℂ) (γ : Path (periodTorusProjection L z) (periodTorusProjection L z)) :
    ∃ w : C(unitInterval,Circle),w 1=w 0 ∧ HasClosedSpinDirectionLift L E μ γ w := by
  obtain ⟨f,η,hf,h0,h1⟩ := periodTorus_loop_plane_lift L z γ
  let χ := actualSpinCharacter L E μ hμ hbase hhom hsurj
  let n : ℤ := (χ η).val
  let θ : C(unitInterval,ℝ) :=
    ⟨fun s => 2*Real.pi*(n:ℝ)*s.1,continuous_const.mul continuous_subtype_val⟩
  let w : C(unitInterval,Circle) := ⟨fun s => Circle.exp (θ s),Circle.exp.continuous.comp θ.continuous⟩
  have hθ : θ 1-θ 0=2*Real.pi*n := by simp [θ]
  have hw : w 1=w 0 := Circle.exp_eq_exp.mpr ⟨n,by linarith [hθ]⟩
  have hn : (n : ZMod 2)=χ η := by simp [n]
  have hp : HasClosedPositiveDirectionLift L χ γ w :=
    (closedPositiveDirectionLift_iff_angle_turning L χ z γ f hf h0 η h1 θ n hθ).mpr hn
  refine ⟨w,hw,?_⟩
  exact (spinModel_positiveDirectionLift_iff L E χ
    (actualSpinModel L E μ hμ hbase hhom hsurj)
    (actualSpinModel_linear L E μ hμ hbase hhom hsurj) μ
    (actualSpinModel_square L E μ hμ hbase hhom hsurj) γ w).mpr hp

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.actualSpin_exists_positive_direction
