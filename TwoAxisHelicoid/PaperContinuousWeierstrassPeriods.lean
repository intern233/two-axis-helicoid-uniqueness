import TwoAxisHelicoid.PaperContinuousKernelPeriods
import TwoAxisHelicoid.PaperZetaQuasiperiods

/-!
# Actual continuous-loop Weierstrass periods in Lemma 2.7(2)

All loop classes below are genuine fundamental-group classes transported through
the proved torus covering isomorphism. Their relation with singular H₁ is a
separate topological identification, not a definition made in this file.
-/
namespace TwoAxisHelicoid
open Complex Set
open unitInterval
attribute [local irreducible] thetaZeta thetaEtaExpression

noncomputable def paperWeierstrassPrimitive (t : ℝ) (c z : ℂ) : ℂ :=
  -thetaZeta t z-c*z

noncomputable def paperWeierstrassPeriod (t : ℝ) (ht : 0<t) (c : ℂ) :
    (rhombicPeriodPair t ht).lattice →+ ℂ :=
  -paperZetaQuasiperiod t ht-
    (AddMonoidHom.mulLeft c).comp (rhombicPeriodPair t ht).lattice.subtype.toAddMonoidHom

theorem paperWeierstrassPrimitive_hasDerivAt {t : ℝ} (ht : 0<t) (c : ℂ) {z : ℂ}
    (hz : z∉(rhombicPeriodPair t ht).lattice) :
    HasDerivAt (paperWeierstrassPrimitive t c)
      ((rhombicPeriodPair t ht).weierstrassP z-c) z := by
  simpa only [neg_neg,mul_one] using!
    (thetaZeta_hasDerivAt_of_pos ht ht hz).neg.sub ((hasDerivAt_id z).const_mul c)

theorem paperWeierstrassPrimitive_increment {t : ℝ} (ht : 0<t) (c : ℂ)
    (ω : (rhombicPeriodPair t ht).lattice) {z : ℂ}
    (hz : z∉(rhombicPeriodPair t ht).lattice) :
    paperWeierstrassPrimitive t c (z+ω)-paperWeierstrassPrimitive t c z=
      paperWeierstrassPeriod t ht c ω := by
  change (-thetaZeta t (z+ω)-c*(z+ω))-(-thetaZeta t z-c*z)=
    -paperZetaQuasiperiod t ht ω-c*(ω:ℂ)
  rw [thetaZeta_add_lattice ht ω hz]
  ring

/-- Every lift of every continuous punctured-torus loop gives the same
actual primitive-endpoint integral. -/
theorem paper_continuous_weierstrass_loop_integral {t : ℝ} (ht : 0<t) (c : ℂ) (z : ℂ)
    (γ : Path (periodTorusProjection (rhombicPeriodPair t ht) z)
      (periodTorusProjection (rhombicPeriodPair t ht) z))
    (hγ : ∀ s,γ s≠0) (f : C(I,ℂ))
    (hf : periodTorusProjection (rhombicPeriodPair t ht) ∘ f=γ) :
    paperWeierstrassPrimitive t c (f 1)-paperWeierstrassPrimitive t c (f 0)=
      paperWeierstrassPeriod t ht c
        ((paperTorusFundamentalGroupIso (rhombicPeriodPair t ht) z (.of (.mk γ))).toAdd) := by
  let ω := (paperTorusFundamentalGroupIso (rhombicPeriodPair t ht) z (.of (.mk γ))).toAdd
  have he : (ω:ℂ)=f 1-f 0 := paperTorusFundamentalGroupIso_lift _ z γ f hf
  have off : f 0∉(rhombicPeriodPair t ht).lattice := by
    intro h
    apply hγ 0
    rw [← congrFun hf 0]
    exact (periodTorusProjection_eq_zero _ _).mpr h
  have ends : f 1=f 0+(ω:ℂ) := by rw [he]; ring
  rw [ends]
  exact paperWeierstrassPrimitive_increment ht c ω off

/-- The ordinary integral on every finite piecewise C¹ lift has precisely
the value asserted for the continuous loop. -/
theorem paper_weierstrass_piecewise_integral {t : ℝ} (ht : 0<t) (c : ℂ)
    (ω : (rhombicPeriodPair t ht).lattice) {z : ℂ}
    (hz : z∉(rhombicPeriodPair t ht).lattice)
    (p : PiecewiseComplexPath ((rhombicPeriodPair t ht).lattice:Set ℂ)ᶜ z (z+ω)) :
    p.integral (fun w => (rhombicPeriodPair t ht).weierstrassP w-c)=
      -paperZetaQuasiperiod t ht ω-c*(ω:ℂ) := by
  have hc : ContinuousOn (fun w => (rhombicPeriodPair t ht).weierstrassP w-c)
      ((rhombicPeriodPair t ht).lattice:Set ℂ)ᶜ := by
    intro w hw
    exact (((rhombicPeriodPair t ht).analyticOnNhd_weierstrassP w hw).continuousAt.sub
      continuousAt_const).continuousWithinAt
  rw [p.integral_eq_sub hc (fun _ hw => paperWeierstrassPrimitive_hasDerivAt ht c hw)]
  exact paperWeierstrassPrimitive_increment ht c ω hz

/-- All three numerical periods of ℘-ν, with the literal ν=π/t-η. -/
theorem paper_lemma_2_7_period_values {t : ℝ} (ht : 0<t) :
    let ν : ℂ := Real.pi/t-thetaEtaExpression t
    paperWeierstrassPeriod t ht ν ⟨2,(rhombicPeriodPair t ht).ω₁_mem_lattice⟩ = -2*Real.pi/t ∧
    paperWeierstrassPeriod t ht ν ⟨1+Complex.I*t,(rhombicPeriodPair t ht).ω₂_mem_lattice⟩ = -Real.pi/t ∧
    paperWeierstrassPeriod t ht ν ⟨2*Complex.I*t,rhombic_vertical_period_mem ht⟩ = 0 := by
  intro ν
  have tn : (t:ℂ)≠0 := Complex.ofReal_ne_zero.mpr ht.ne'
  change (-paperZetaQuasiperiod t ht ⟨2,_⟩-ν*2 = -2*Real.pi/t) ∧
    (-paperZetaQuasiperiod t ht ⟨1+Complex.I*t,_⟩-ν*(1+Complex.I*t) = -Real.pi/t) ∧
    (-paperZetaQuasiperiod t ht ⟨2*Complex.I*t,_⟩-ν*(2*Complex.I*t) = 0)
  rw [paperZetaQuasiperiod_two,paperZetaQuasiperiod_tau,paperZetaQuasiperiod_vertical]
  dsimp [ν]
  constructor
  · ring
  constructor <;> field_simp [tn] <;> ring

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.paper_continuous_weierstrass_loop_integral
#print axioms TwoAxisHelicoid.paper_weierstrass_piecewise_integral
#print axioms TwoAxisHelicoid.paper_lemma_2_7_period_values
