import TwoAxisHelicoid.PaperAllNearbySpatialMarksOfATrueRegularSecondaryDiskHaveUniformProjectedGraphsWhoseEntireSectionsStayInsideTheCentralQuarterOfTheirGenuineConformalParameterDisks
import TwoAxisHelicoid.PaperOneInteriorObservationOfAPositiveHarmonicDiskBoundsItsCenter
import TwoAxisHelicoid.PositiveHarmonicDiskGradient
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric InnerProductSpace Complex
open scoped Topology RealInnerProductSpace
/-- A genuine flat height near the parameter point determines the
unoriented physical unit normal at that point. -/
theorem CenteredOriginalLimitDisk.flat_height_determines_its_actual_unoriented_chart_normal
    {s:PaperSurface}{q:ℕ→s.carrier}{b:ℕ→ℝ}{l:Ultrafilter ℕ}(Q:CenteredOriginalLimitDisk s q b l)
    {u:ℂ}(iu:u∈ball (0:ℂ) Q.radius){n:E3}(unit:‖n‖=1){h:ℝ}
    (flat:∀ᶠ z in 𝓝 u,inner ℝ n (coordinateToEuclidean (Q.position z))=h):
    euclideanUnitChartNormal Q.position u=n ∨ euclideanUnitChartNormal Q.position u= -n:=by
  let D:=coordinateToEuclidean.comp (fderiv ℝ Q.position u)
  have diff:=coordinateToEuclidean.hasFDerivAt.comp u (Q.analytic u iu).differentiableAt.hasFDerivAt
  have orth:∀v:ℂ,inner ℝ (D v) n=0:=by
    have jet:=((innerSL ℝ n).hasFDerivAt.comp u diff).fderiv
    have zero:fderiv ℝ ((innerSL ℝ n) ∘ coordinateToEuclidean ∘ Q.position) u=0:=by
      have eqat:((innerSL ℝ n) ∘ coordinateToEuclidean ∘ Q.position)=ᶠ[𝓝 u] fun _=>h:=flat
      rw [eqat.fderiv_eq];simp
    intro v
    exact (real_inner_comm n (D v)).trans (DFunLike.congr_fun (jet.symm.trans zero) v)
  exact regular_plane_unit_normal_choices (surfaceCartesianEquiv.symm.injective.comp (Q.regular u iu)) unit (euclideanUnitChartNormal_unit (Q.regular u iu)) orth (fun v=>(chartEuclideanTangent_iff_unitNormal (F:=Q.position) (e:=OpenPartialHomeomorph.refl ℂ) (Q.regular u iu) (D v)).mp ⟨v,rfl⟩)
/-- Positive harmonic height remains at most triple its center value on
the conformal disk of one fourth the original radius. -/
theorem a_positive_harmonic_height_on_a_disk_is_bounded_by_three_times_its_center_value_on_its_central_quarter
    {h:ℂ→ℝ}{R:ℝ}(rp:0<R)(harm:HarmonicOnNhd h (ball 0 R))(pos:∀z∈ball (0:ℂ) R,0<h z)
    {u:ℂ}(inside:‖u‖<R/4):h u≤3*h 0:=by
  obtain ⟨F,an,eq⟩:=harm.exists_analyticOnNhd_ball_re_eq
  have ip:u∈ball (0:ℂ) R:=mem_ball_zero_iff.mpr (by linarith)
  have zero:(0:ℂ)∈ball u (R/2):=by rw [mem_ball,dist_zero_left];linarith
  have sub:ball u (R/2)⊆ball (0:ℂ) R:=by
    intro v hv
    have a:=mem_ball.mp hv
    have s:=dist_triangle v u 0
    rw [dist_zero_right] at s
    change dist v 0<R
    rw [dist_zero_right]
    linarith [dist_zero_right u]
  have hol:DifferentiableOn ℂ F (ball u (R/2)):=fun v hv=>(an v (sub hv)).differentiableAt.differentiableWithinAt
  have realpart(v:ℂ)(hv:v∈ball (0:ℂ) R):(F v).re=h v:=eq hv
  have high(v:ℂ)(hv:v∈ball u (R/2)):0<(F v).re:=by rw [realpart v (sub hv)];exact pos v (sub hv)
  have obs:=positive_holomorphic_real_part_disk_interior_observation (half_pos rp) hol high zero
  rw [dist_zero_left,realpart u ip,realpart 0 (mem_ball_self rp)] at obs
  have p:=pos 0 (mem_ball_self rp)
  have pu:=pos u ip
  by_contra! fail
  have first:0<R/2-‖u‖:=by linarith
  nlinarith [mul_pos (sub_pos.mpr fail) first, mul_pos (show 0<R-4*‖u‖ by linarith) p]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.CenteredOriginalLimitDisk.flat_height_determines_its_actual_unoriented_chart_normal
#print axioms TwoAxisHelicoid.Paper.a_positive_harmonic_height_on_a_disk_is_bounded_by_three_times_its_center_value_on_its_central_quarter
