import TwoAxisHelicoid.PaperTheComplexDifferentialOfARealHarmonicHeightOnAnyConformalDiskIsControlledByTheActualHeightOscillationOnItsBoundaryCircle
import TwoAxisHelicoid.PaperDiskHarnackNearContact
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Metric InnerProductSpace Topology
open scoped Topology ComplexConjugate
/-- A positive full-turn real increment controls even the oscillation of its complex companion, with no control on its phase. The relative error tends to zero on a fixed interior window of an expanding logarithmic disk. -/
theorem a_holomorphic_positive_real_increment_on_an_actual_disk_has_on_its_central_half_a_linear_complex_oscillation_bound_in_terms_of_its_own_marked_real_value
    (D:ℂ→ℂ){c:ℂ}{R:ℝ}(rp:0<R)(df:DifferentiableOn ℂ D (ball c R))
    (pos:∀z∈ball c R,0<(D z).re){w:ℂ}(hw:dist w c ≤ R/2):
    ‖D w-D c‖ ≤ 4*dist w c*(D c).re/R:=by
  let Q(z:ℂ):=(D z-D c)/(D z+conj (D c))
  have cp:0<(D c).re:=pos _ (mem_ball_self rp)
  have ne(z:ℂ)(hz:z∈ball c R):D z+conj (D c)≠0:=by
    intro e
    have rr:=congrArg re e
    simp at rr
    linarith [pos _ hz]
  have dq:DifferentiableOn ℂ Q (ball c R):=fun z hz=>((df z hz).sub_const _).div ((df z hz).add_const _) (ne z hz)
  have qc:Q c=0:=by simp [Q]
  have maps:MapsTo Q (ball c R) (closedBall (Q c) 1):=by
    intro z hz
    rw [qc,mem_closedBall_zero_iff]
    change ‖(D z-D c)/(D z+conj (D c))‖≤1
    rw [norm_div,div_le_one (norm_pos_iff.mpr (ne z hz))]
    have eq:‖D z+conj (D c)‖^2-‖D z-D c‖^2=4*(D z).re*(D c).re:=by
      simp only [Complex.sq_norm,Complex.normSq_apply,add_re,add_im,conj_re,conj_im,sub_re,sub_im];ring
    nlinarith [pos z hz,norm_nonneg (D z+conj (D c))]
  have wz:w∈ball c R:=hw.trans_lt (half_lt_self rp)
  have sh:=Complex.dist_le_div_mul_dist_of_mapsTo_ball dq maps wz
  rw [qc,dist_zero_right] at sh
  change ‖(D w-D c)/(D w+conj (D c))‖ ≤ 1/R*dist w c at sh
  rw [norm_div] at sh
  have absden:‖D w+conj (D c)‖ ≤ ‖D w-D c‖+2*(D c).re:=by
    have eq:D w+conj (D c)=(D w-D c)+((2*(D c).re:ℝ):ℂ):=by apply Complex.ext <;> simp <;> ring
    rw [eq]
    simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos cp] using norm_add_le (D w-D c) (((2*(D c).re:ℝ):ℂ))
  have d:=((div_le_iff₀ (norm_pos_iff.mpr (ne w wz))).mp sh).trans (mul_le_mul_of_nonneg_left absden (by positivity))
  have de:‖D w-D c‖*R ≤ dist w c*(‖D w-D c‖+2*(D c).re):=by
    apply (le_div_iff₀ rp).mp
    calc ‖D w-D c‖ ≤ 1/R*dist w c*(‖D w-D c‖+2*(D c).re):=d
         _=_:=by ring
  apply (le_div_iff₀ rp).mpr
  nlinarith [mul_le_mul_of_nonneg_right hw (norm_nonneg (D w-D c))]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_holomorphic_positive_real_increment_on_an_actual_disk_has_on_its_central_half_a_linear_complex_oscillation_bound_in_terms_of_its_own_marked_real_value
