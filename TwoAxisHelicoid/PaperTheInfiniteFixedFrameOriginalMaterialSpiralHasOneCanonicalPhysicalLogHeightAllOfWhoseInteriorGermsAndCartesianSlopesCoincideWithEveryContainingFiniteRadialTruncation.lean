import TwoAxisHelicoid.PaperTheActualCanonicalHeightGapAndTrueCartesianSlopeJumpOfTheGenuineFixedFrameOriginalSpiralObeyUniformFourthRootAndThreeQuartersRadialBoundsFromItsArbitrarilyThinPhysicalInnerAnnulus
import TwoAxisHelicoid.PaperTheActualCartesianSlopeOfAPhysicalLogarithmicHeightAndItsFullTurnDifferenceHaveSquaredNormExactlyTheNormalizedLogarithmicGradientSquaredDividedByTheSquaredExponentialRadius

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology RealInnerProductSpace

def originalInfiniteSpiralTruncation {M:Type*}[TopologicalSpace M]{B:ℝ}
    (F:C(Ici (1:ℝ) × Icc (0:ℝ) B,M))(R:ℝ):C(Icc (1:ℝ) R × Icc (0:ℝ) B,M):=
  ⟨fun z=>F (⟨z.1.val,z.1.property.1⟩,z.2),F.continuous.comp (((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk continuous_snd)⟩

def originalInfiniteSpiralLogHeight (s:PaperSurface){B:ℝ}(F:C(Ici (1:ℝ) × Icc (0:ℝ) B,s.carrier))(a:ℝ)(m:E3)(z:ℂ):ℝ:=by
  classical
  exact if hz:1≤Real.exp z.re ∧ z.im/(2*Real.pi)∈Icc 0 B then
    inner ℝ (a • coordinateToEuclidean (s.position (F (⟨Real.exp z.re,hz.1⟩,⟨z.im/(2*Real.pi),hz.2⟩)))) m else 0

theorem originalInfiniteSpiralLogHeight_eq_on_every_closed_truncation (s:PaperSurface){B R:ℝ}
    (F:C(Ici (1:ℝ) × Icc (0:ℝ) B,s.carrier))(a:ℝ)(m:E3){z:ℂ}(hz:originalFixedFrameClosedLogParameters R B z):
    originalInfiniteSpiralLogHeight s F a m z=originalFixedFrameLogHeight s (originalInfiniteSpiralTruncation F R) a m z:=by
  rw [originalFixedFrameLogHeight_at_closed_parameter s _ a m hz]
  simp only [originalInfiniteSpiralLogHeight,dite_eq_left (show 1≤Real.exp z.re ∧ z.im/(2*Real.pi)∈Icc 0 B from ⟨hz.1.1,hz.2⟩)]
  rfl

theorem originalInfiniteSpiralLogHeight_and_cartesian_slope_agree_on_every_finite_open_truncation (s:PaperSurface){B R:ℝ}
    (F:C(Ici (1:ℝ) × Icc (0:ℝ) B,s.carrier))(a:ℝ)(m:E3)(rp:0<R){z:ℂ}(zz:z∈originalFixedFrameLogDomain R B):
    let h:=originalInfiniteSpiralLogHeight s F a m
    let f:=originalFixedFrameLogHeight s (originalInfiniteSpiralTruncation F R) a m
    h=ᶠ[𝓝 z] f ∧ materialCartesianSlopeOfLogHeight h 1 z=materialCartesianSlopeOfLogHeight f 1 z:=by
  intro h f
  have equal:h=ᶠ[𝓝 z] f:=by
    filter_upwards [(originalFixedFrameLogDomain_open_convex R B).1.mem_nhds zz] with w inside
    exact originalInfiniteSpiralLogHeight_eq_on_every_closed_truncation s F a m (originalFixedFrameLogDomain_subset_closed rp inside)
  refine ⟨equal,?_⟩
  obtain ⟨_,inv,_,_⟩:=the_true_unit_logarithmic_projection_has_a_continuous_local_two_sided_inverse_in_a_whole_neighborhood z
  have kq:materialHorizontalLogInverse 1 z (exp z)=z:=(the_true_unit_logarithmic_projection_has_a_continuous_local_two_sided_inverse_in_a_whole_neighborhood z).1
  have cont:ContinuousAt (materialHorizontalLogInverse 1 z) (exp z):=inv.self_of_nhds
  have tends:Tendsto (materialHorizontalLogInverse 1 z) (𝓝 (exp z)) (𝓝 z):=by simpa only [kq] using cont.tendsto
  have germ:(h ∘ materialHorizontalLogInverse 1 z)=ᶠ[𝓝 (exp z)] (f ∘ materialHorizontalLogInverse 1 z):=tends.eventually equal
  unfold materialCartesianSlopeOfLogHeight
  simp only [materialHorizontalLogProjection,mul_one,Complex.ofReal_one]
  rw [germ.fderiv_eq]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.originalInfiniteSpiralLogHeight_and_cartesian_slope_agree_on_every_finite_open_truncation
