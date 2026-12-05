import TwoAxisHelicoid.PaperOmittedRealSegment
import TwoAxisHelicoid.EvenPuncturedPrimitive
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Topology.Baire.Lemmas
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function Complex
open scoped Topology
/-- On a punctured disk, an essential holomorphic height hits a dense
residual set of exact real values at every depth. The proof uses the
omitted-segment extension and Baire, without any Picard theorem. -/
theorem an_essential_puncture_has_a_dense_residual_family_of_cofinally_repeated_real_fibers
    {F:ℂ→ℂ}{R:ℝ}(rp:0<R)
    (hol:∀z:ℂ,0<‖z‖→‖z‖<R→DifferentiableAt ℂ F z)(essential:¬ MeromorphicAt F 0):
    ∃U:ℕ→Set ℝ,(∀n,IsOpen (U n) ∧ Dense (U n)) ∧ Dense (⋂n,U n) ∧
      ∀a∈⋂n,U n,∀r>0,∃z:ℂ,0<‖z‖ ∧ ‖z‖<r ∧ F z=(a:ℂ):=by
  let rad:=fun n:ℕ=>min R (1/((n:ℝ)+1))
  have pos(n:ℕ):0<rad n:=lt_min rp (by positivity)
  let D:=fun n:ℕ=>{z:ℂ|0<‖z‖ ∧ ‖z‖<rad n}
  let U:=fun n:ℕ=>Complex.ofReal ⁻¹' (F '' D n)
  have op(n:ℕ):IsOpen (D n):=(isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have near(n:ℕ):∀ᶠ z in 𝓝[≠] (0:ℂ),z∈D n:=by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (ball_mem_nhds (0:ℂ) (pos n))] with z zn small
    exact ⟨norm_pos_iff.mpr zn,mem_ball_zero_iff.mp small⟩
  have diff(n:ℕ):DifferentiableOn ℂ F (D n):=fun z hz=>(hol z hz.1 (hz.2.trans_le (min_le_left _ _))).differentiableWithinAt
  have both(n:ℕ):IsOpen (U n) ∧ Dense (U n):=by
    have an:AnalyticOnNhd ℂ F (D n):=(diff n).analyticOnNhd (op n)
    rcases an.is_constant_or_isOpen (complex_open_annulus_isPreconnected (r:=0) (R:=rad n) le_rfl) with ⟨v,fixed⟩|opened
    · exact False.elim (essential ((MeromorphicAt.const v 0).congr ((near n).mono (fun z hz=>(fixed z hz).symm))))
    refine ⟨(opened _ Subset.rfl (op n)).preimage Complex.continuous_ofReal,dense_iff_inter_open.mpr ?_⟩
    rintro V vo ⟨x,xv⟩
    by_contra empty
    obtain ⟨δ,dp,ball⟩:=Metric.isOpen_iff.mp vo x xv
    let b:=x+δ/2
    have ab:x<b:=by dsimp [b];linarith
    apply essential (meromorphic_of_avoided_real_segment ab ((near n).mono (fun z hz=>hol z hz.1 (hz.2.trans_le (min_le_left _ _)))) ?_)
    filter_upwards [near n] with z hz a ha eq
    apply empty
    refine ⟨a,ball ?_,⟨z,hz,eq⟩⟩
    change |a-x|<δ
    rw [abs_of_nonneg (sub_nonneg.mpr ha.1)]
    have upper:a≤x+δ/2:=ha.2
    linarith
  refine ⟨U,both,dense_iInter_of_isOpen (fun n=>(both n).1) (fun n=>(both n).2),?_⟩
  intro a every r small
  obtain ⟨n,nn⟩:=exists_nat_one_div_lt small
  obtain ⟨z,zin,eq⟩:=mem_iInter.mp every n
  exact ⟨z,zin.1,zin.2.trans_le ((min_le_right _ _).trans nn.le),eq⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.an_essential_puncture_has_a_dense_residual_family_of_cofinally_repeated_real_fibers
