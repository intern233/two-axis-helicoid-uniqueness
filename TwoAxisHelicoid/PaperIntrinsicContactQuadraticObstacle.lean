import TwoAxisHelicoid.PaperPhysicalLipschitzPathFlux

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace NNReal

/-- The tangent remainder for the Euclidean norm has a global quadratic upper bound. -/
theorem physical_norm_tangent_quadratic_upper (y z:E3)(yp:0<‖y‖):
    ‖z‖-‖y‖-inner ℝ (z-y) y/‖y‖ ≤ ‖z-y‖^2/(2*‖y‖):=by
  have sq:=norm_sub_sq_real z y
  have id:inner ℝ (z-y) y=inner ℝ z y-‖y‖^2:=by rw [inner_sub_left,real_inner_self_eq_norm_sq]
  rw [id]
  field_simp [yp.ne']
  nlinarith [sq_nonneg (‖z‖-‖y‖)]

/-- At an actual flux-height maximizer, every physical intrinsic path
obeys a one-sided tangent-plane inequality with explicit quadratic error. -/
theorem conical_contact_path_quadratic_support
    (Z:ℂ→E3)(F:ℂ→ℂ)(φ:E3→ℝ)(m:E3)(b:ℝ)(unit:‖m‖=1)
    (emb:Topology.IsEmbedding (fun w:complexUnitDisk=>Z (w:ℂ)))
    (geo:∀w∈complexUnitDisk,HarmonicAt Z w ∧
      (inner ℝ (fderiv ℝ Z w 1) (fderiv ℝ Z w I)=0 ∧ ‖fderiv ℝ Z w 1‖=‖fderiv ℝ Z w I‖) ∧ Injective (fderiv ℝ Z w))
    (an:AnalyticOnNhd ℂ F complexUnitDisk)
    (rep:∀w∈complexUnitDisk,(F w).re=inner ℝ (Z w) m ∧ (F w).im=φ (Z w)+b)
    {y:E3}{κ slope:ℝ}(yp:0<‖y‖)(kp:0≤κ)(lp:0<slope)
    (mx:let g:=fun x:E3=>inner ℝ x m-κ*‖x‖
      ∀z∈range (fun w:complexUnitDisk=>Z (w:ℂ)),‖z‖≤1 → g y<g z → slope*(g z-g y) < |φ y|-|φ z|)
    (γ:unitInterval→E3){K:ℝ≥0}(lip:LipschitzWith K γ)(start:γ 0=y)(end_norm:‖γ 1‖≤1)
    (inside:∀t,γ t∈range (fun w:complexUnitDisk=>Z (w:ℂ))):
    inner ℝ (γ 1-y) (m-(κ/‖y‖) • y)≤4*(K:ℝ)/slope + κ*‖γ 1-y‖^2/(2*‖y‖):=by
  let z:=γ 1
  let g(x:E3):=inner ℝ x m-κ*‖x‖
  have inc:g z-g y≤4*(K:ℝ)/slope:=by
    by_cases inc:g y<g z
    · have gain:=mx z (inside 1) end_norm inc
      have bd:=embedded_disk_flux_along_lipschitz_physical_path Z F φ m b unit emb geo an rep γ lip inside
      rw [start] at bd
      have atmost:|φ y|-|φ z|≤|φ z-φ y|:=by
        simpa only [Real.norm_eq_abs,abs_sub_comm] using norm_sub_norm_le (φ y) (φ z)
      exact (le_div_iff₀ lp).mpr (by rw [mul_comm];exact gain.le.trans (atmost.trans bd))
    · exact (sub_nonpos.mpr (not_lt.mp inc)).trans (by positivity)
  have re:=mul_le_mul_of_nonneg_left (physical_norm_tangent_quadratic_upper y z yp) kp
  change inner ℝ (z-y) _≤_
  rw [inner_sub_right,real_inner_smul_right,inner_sub_left]
  dsimp [g] at inc
  calc
    _ = (inner ℝ z m-κ*‖z‖-(inner ℝ y m-κ*‖y‖))
      +κ*(‖z‖-‖y‖-inner ℝ (z-y) y/‖y‖):=by ring
    _ ≤ 4*(K:ℝ)/slope+κ*(‖z-y‖^2/(2*‖y‖)):=add_le_add inc re
    _ = _:=by dsimp [z];ring
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.conical_contact_path_quadratic_support
