import TwoAxisHelicoid.PaperSpinTerminalInfinityFactor
import TwoAxisHelicoid.PaperSpinCenteredSphereDisks
import TwoAxisHelicoid.PaperSpinRealInfinityConjugation
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Complex
open scoped Topology ContDiff Manifold
local notation "Cp" => 𝓘(ℂ,ℂ)

def spinTerminalCompactRead (g:ℕ) (p:(SpinOddBranchModel.standardReal g).Curve):SpinRiemannSphere:=
  (show OnePoint (SpinAffineSheet (SpinOddBranchModel.standardReal g).S) from p).elim SpinRiemannSphere.infinity
    (fun q=>SpinRiemannSphere.finite (q.val.2/spinPairedUnit (Finset.range g) q.val.1))

def spinTerminalCompactInverse (g:ℕ) (p:SpinRiemannSphere):(SpinOddBranchModel.standardReal g).Curve:=
  (show OnePoint ℂ from p).elim (SpinOddBranchModel.standardReal g).infinity (spinTerminalChartFinite g).point

theorem spinTerminal_compact_germ (g:ℕ):
    ∀ᶠ w in 𝓝 (0:ℂ),spinTerminalCompactRead g ((SpinOddBranchModel.standardReal g).atInfinity.symm w)=
      SpinRiemannSphere.pole.symm (spinTerminalInfinityRead g w):=by
  let B:=SpinOddBranchModel.standardReal g
  let E:=spinTerminalInfinityFactor g
  let A:=spinBranchInfinityUnit B.S
  have nE:E 0≠0:=by rw [show E 0=1 from (spinTerminalInfinityFactor_standard g).2];exact one_ne_zero
  have nA:A 0≠0:=by rw [show A 0=1 from spinBranchInfinityUnit_at_zero B.S];exact one_ne_zero
  filter_upwards [(spinTerminalInfinityFactor_standard g).1.continuousAt.eventually_ne nE,
    (spinBranchInfinityUnit_regular B.S).continuousAt.eventually_ne nA] with w eu au
  by_cases zero:w=0
  · subst w
    change spinTerminalCompactRead g (B.E.filledInverse 0)=SpinRiemannSphere.pole.symm (spinTerminalInfinityRead g 0)
    rw [(spinTerminalInfinityRead_normalized g).2.1,SpinRiemannSphere.pole_inverse,SpinRiemannSphere.inversion_zero]
    simp [PuncturedComplexEnd.filledInverse,spinTerminalCompactRead]
  · change spinTerminalCompactRead g (B.atInfinity.symm w)=_
    rw [B.infinity_is_finite_at_nonzero zero]
    let p:=B.E.coord.symm w
    have formula:=B.infinity_inverse zero
    rw [B.infinity_is_finite_at_nonzero zero] at formula
    change p.val=spinBranchInfinityParam B.S B.g w at formula
    have x:p.val.1=(w^2)⁻¹:=congrArg Prod.fst formula
    have y:p.val.2=A w/w^(2*g+1):=congrArg Prod.snd formula
    have rn:spinTerminalInfinityRead g w≠0:=div_ne_zero (mul_ne_zero zero eu) au
    rw [SpinRiemannSphere.pole_inverse,SpinRiemannSphere.finite_inversion rn]
    apply congrArg SpinRiemannSphere.finite
    change p.val.2/spinPairedUnit (Finset.range g) p.val.1=(w*E w/A w)⁻¹
    rw [x,y,spinTerminalInfinityFactor_identity g zero,pow_succ]
    change A w/(w^(2*g)*w)/(E w/w^(2*g))=_
    field_simp

theorem spin_local_normalized_analytic_inverse {h:ℂ→ℂ} (hol:AnalyticAt ℂ h 0) (hz:h 0=0) (der:deriv h 0=1):
    ∃ k:ℂ→ℂ,AnalyticAt ℂ k 0 ∧ k 0=0 ∧ ∀ᶠ s in 𝓝 (0:ℂ),h (k s)=s:=by
  let I:=ContinuousLinearEquiv.refl ℂ ℂ
  have d:HasFDerivAt h (I : ℂ→L[ℂ]ℂ) 0:=by
    have df:=hol.differentiableAt.hasDerivAt
    rw [der] at df
    convert df.hasFDerivAt using 1
    ext
    simp [I]
  have sm:ContDiffAt ℂ ω h 0:=hol.contDiffAt
  let k:=sm.localInverse d (by simp)
  have reg:ContDiffAt ℂ ω k (h 0):=sm.to_localInverse d (by simp)
  have at0:k (h 0)=0:=sm.localInverse_apply_image d (by simp)
  have right:∀ᶠ s in 𝓝 (h 0),h (k s)=s:=(sm.hasStrictFDerivAt' d (by simp)).eventually_right_inverse
  rw [hz] at reg at0 right
  exact ⟨k,reg.analyticAt,at0,right⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinTerminal_compact_germ
#print axioms TwoAxisHelicoid.Paper.spin_local_normalized_analytic_inverse
