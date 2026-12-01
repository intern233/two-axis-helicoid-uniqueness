import TwoAxisHelicoid.PaperScaledModelNormalData
import TwoAxisHelicoid.PaperContinuousPeriodCriterion

/-! Every continuous loop of the actual punctured torus has a lift.
Its coordinate integral is defined by a genuine complex primitive and
agrees with the ordinary line integral on every piecewise C1 lift. -/

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set
open unitInterval
set_option maxHeartbeats 1200000

def scaledModelComplexPrimitive (κ : ℝ) (j : Fin 3) (z : ℂ) : ℂ :=
  (κ:ℂ)*paperCoordinatePrimitive t0 a0 1 certifiedClosedParameters.height_pos j z

theorem scaledModelComplexPrimitive_hasDerivAt (κ : ℝ) (j : Fin 3)
    {z : ℂ} (hz : z∉certifiedPeriodPair.lattice) :
    HasDerivAt (scaledModelComplexPrimitive κ j) ((κ:ℂ)*paperPhi0 z j) z :=
  (paperCoordinatePrimitive_hasDerivAt certifiedClosedParameters.height_pos a0 1 j hz).const_mul (κ:ℂ)

theorem scaled_model_ordinary_integral_eq_complex_increment (κ : ℝ)
    {x y : ℂ} (p : PiecewiseComplexPath certifiedPeriodPair.latticeᶜ x y) (j : Fin 3) :
    p.integral (fun z => (κ:ℂ)*paperPhi0 z j)=
      scaledModelComplexPrimitive κ j y-scaledModelComplexPrimitive κ j x := by
  exact p.integral_eq_sub
    (continuousOn_const.mul ((continuous_apply j).continuousOn.comp paperPhi0_analytic.continuousOn
      (mapsTo_univ _ _))) (fun _ hz => scaledModelComplexPrimitive_hasDerivAt κ j hz)

theorem scaled_model_all_continuous_torus_periods (κ : ℝ)
    (q : PeriodTorus certifiedPeriodPair) (γ : Path q q) (hγ : ∀ s,γ s≠0) :
    (∃ f : C(I,ℂ),periodTorusProjection certifiedPeriodPair ∘ f=γ) ∧
    ∀ f : C(I,ℂ),periodTorusProjection certifiedPeriodPair ∘ f=γ → ∀ j : Fin 3,
      (scaledModelComplexPrimitive κ j (f 1)-scaledModelComplexPrimitive κ j (f 0)).re=0 := by
  constructor
  · obtain ⟨z,hz⟩ := Quotient.exists_rep q
    have hproj : periodTorusProjection certifiedPeriodPair z=q := hz
    subst q
    obtain ⟨f,_,hf⟩ := paper_torus_loop_exists_lift certifiedPeriodPair z γ
    exact ⟨f,hf⟩
  · intro f hf j
    have hp := (all_continuous_coordinate_periods_iff certifiedClosedParameters.height_pos
      certifiedClosedParameters.abscissa_mem one_ne_zero certifiedClosedParameters.vertical_closed).mpr
      certifiedClosedParameters.horizontal_closed q γ hγ f hf j
    simp only [scaledModelComplexPrimitive,Complex.sub_re,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    rw [Complex.sub_re] at hp
    linear_combination κ*hp

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.scaled_model_ordinary_integral_eq_complex_increment
#print axioms TwoAxisHelicoid.Paper.scaled_model_all_continuous_torus_periods
