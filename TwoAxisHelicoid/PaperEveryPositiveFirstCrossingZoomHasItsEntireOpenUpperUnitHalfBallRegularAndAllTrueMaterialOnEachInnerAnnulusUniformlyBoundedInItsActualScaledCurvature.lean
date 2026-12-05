import TwoAxisHelicoid.PaperActualCurvatureConcentrationsInAnyMovingSecondaryZoomFormAClosedSetAndEachAdmitsNormalizedConvergingOriginalCoresWithGrowingSelfControlledIntrinsicWindowsOnTheSameFilter
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- In the chosen positive unit half-ball every original sheet satisfies
the radius-dependent reciprocal estimate. The centre still concentrates
true curvature in these units. -/
theorem every_first_crossing_zoom_with_bounded_positive_inner_distance_curvature_product_has_its_origin_genuinely_singular_and_its_entire_open_positive_unit_half_ball_regular
    (s:PaperSurface){l:Filter ℕ}[l.NeBot]{a t:ℕ→ℝ}(p:ℕ→s.carrier)(n:E3){H:ℝ}
    (tp:∀ᶠ i in l,0<t i):
    let X:=fun i (v:s.carrier)=>a i • coordinateToEuclidean (s.position v)
    let o:=fun i=>X i (p i)
    let κ:=fun i=>surfaceCurvatureScale (fun v=>a i • s.position v)
    let d:=fun i (v:s.carrier)=>dist (X i v) (o i)
    let Z:=fun i (v:s.carrier)=>(t i)⁻¹ • (X i v-o i)
    Tendsto (fun i=>t i*κ i (p i)) l atTop→
    (∀ᶠ i in l,∀v:s.carrier,0≤ inner ℝ (X i v-o i) n→d i v<t i→d i v*κ i v<H)→
    let S:=ActualSecondaryCurvatureConcentrations s a t o l
    (0:E3)∈S ∧ (∀x:E3,0< inner ℝ x n→‖x‖<1→x∉S) ∧
      ∀ρ>0,∀ᶠ i in l,∀v:s.carrier,0≤ inner ℝ (Z i v) n→ρ≤‖Z i v‖→‖Z i v‖<1→t i*κ i v<H/ρ := by
  intro X o κ d Z large bounds S
  have uniform(ρ:ℝ)(rp:0<ρ):∀ᶠ i in l,∀v:s.carrier,0≤ inner ℝ (Z i v) n→ρ≤‖Z i v‖→‖Z i v‖<1→t i*κ i v<H/ρ:=by
    filter_upwards [tp,bounds] with i pos bound v sign low top
    have sz:‖Z i v‖=d i v/t i:=by
      rw [show Z i v=(t i)⁻¹ • (X i v-o i) from rfl,norm_smul,Real.norm_of_nonneg (inv_pos.mpr pos).le,←dist_eq_norm,←div_eq_inv_mul]
    have side:0≤ inner ℝ (X i v-o i) n:=by
      change 0≤ inner ℝ ((t i)⁻¹ • (X i v-o i)) n at sign
      rw [real_inner_smul_left] at sign
      exact nonneg_of_mul_nonneg_right sign (inv_pos.mpr pos)
    have lt:=bound v side ((div_lt_one pos).mp (sz ▸ top))
    have le:= (le_div_iff₀ pos).mp (sz ▸ low)
    have nonneg:0≤κ i v:=Real.sqrt_nonneg _
    apply (lt_div_iff₀ rp).mpr
    nlinarith only [mul_le_mul_of_nonneg_right le nonneg,lt]
  refine ⟨?_,?_,uniform⟩
  · intro ε ep H
    filter_upwards [large.eventually_gt_atTop H] with i high
    exact ⟨p i,by simpa only [o,X,sub_self,smul_zero,dist_self] using ep,high⟩
  · intro x above small hit
    have nz:x≠0:=by intro eq;simp only [eq,inner_zero_left,lt_self_iff_false] at above
    let ρ:=‖x‖/2
    have rp:0<ρ:=half_pos (norm_pos_iff.mpr nz)
    let U:={z:E3|0< inner ℝ z n ∧ ρ<‖z‖ ∧ ‖z‖<1}
    have u₁:IsOpen {z:E3|0< inner ℝ z n}:=isOpen_lt continuous_const (continuous_id.inner continuous_const)
    have u₂:IsOpen {z:E3|ρ<‖z‖}:=isOpen_lt continuous_const continuous_norm
    have u₃:IsOpen {z:E3|‖z‖<1}:=isOpen_lt continuous_norm continuous_const
    have uopen:IsOpen U:=u₁.inter (u₂.inter u₃)
    have mem:x∈U:=⟨above,half_lt_self (norm_pos_iff.mpr nz),small⟩
    obtain ⟨ε,ep,inc⟩:=Metric.isOpen_iff.mp uopen x mem
    have contradiction:∀ᶠ i in l,False:=by
      filter_upwards [uniform ρ rp,hit ε ep (H/ρ)] with i control ⟨q,near,big⟩
      have inU:Z i q∈U:=inc near
      exact (control q inU.1.le inU.2.1.le inU.2.2).not_gt big
    exact (Filter.Eventually.exists contradiction).elim (fun _ h=>h)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_first_crossing_zoom_with_bounded_positive_inner_distance_curvature_product_has_its_origin_genuinely_singular_and_its_entire_open_positive_unit_half_ball_regular
