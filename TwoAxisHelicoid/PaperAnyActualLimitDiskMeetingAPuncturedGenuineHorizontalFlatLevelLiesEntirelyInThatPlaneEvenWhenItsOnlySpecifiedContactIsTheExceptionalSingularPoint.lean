import TwoAxisHelicoid.PaperEveryGenuinePlanarGermOnAnIntermediateFirstMergerZoomLiesAtTheExactHeightOfATrueCurvatureSingularityWithoutAnyPriorRestrictionOnTheNormalOfTheGerm
import TwoAxisHelicoid.PaperAMinimalLimitDiskWhoseIntersectionsWithACentralPlaneAreTangentialOffOneMarkedPointLiesInTheWholePlane
import TwoAxisHelicoid.ParameterizedAnalyticImmersion
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology ContDiff
/-- A centered true disk can first meet a planar level at its missing
point. Local injectivity of the immersion and the harmonic zero fiber
still force a flat germ there and analytic continuation across the disk. -/
theorem a_true_immersed_centered_limit_disk_meeting_a_plane_covered_by_flat_germs_away_from_one_point_is_entirely_in_that_plane
    {s:PaperSurface}{q:ℕ→s.carrier}{b:ℕ→ℝ}{l:Ultrafilter ℕ}(bp:∀i,0<b i)
    (Q:CenteredOriginalLimitDisk s q b l)(n y:E3){u:ℂ}(inside:u∈ball (0:ℂ) Q.radius)
    (level:inner ℝ n (coordinateToEuclidean (Q.position u))=inner ℝ n y)
    (flat:∀z:E3,inner ℝ n z=inner ℝ n y → z≠y → HasCenteredOriginalFlatGerm s q b l n (inner ℝ n y) z):
    ∀v∈ball (0:ℂ) Q.radius,inner ℝ n (coordinateToEuclidean (Q.position v))=inner ℝ n y := by
  let X:=fun z:ℂ=>coordinateToEuclidean (Q.position z)
  change inner ℝ n (X u)=inner ℝ n y at level
  by_cases atY:X u=y
  · let F : ℝ × ℂ → Fin 3 → ℝ :=fun z=>Q.position z.2
    have an:AnalyticAt ℝ F (0,u):=(Q.analytic u inside).comp_of_eq analyticAt_snd rfl
    obtain ⟨V,Vn,U,Un,inj⟩:=parameterized_immersion_locally_injective an (Q.regular u inside)
    obtain ⟨r,rp,sub⟩:=Metric.mem_nhds_iff.mp (inter_mem Un (isOpen_ball.mem_nhds inside))
    let H:=fun z:ℂ=>inner ℝ n (X z)-inner ℝ n y
    have harm:HarmonicOnNhd H (ball u r):=fun z hz=>((Q.harmonic z (sub hz).2).comp_CLM ((innerSL ℝ n).comp coordinateToEuclidean)).sub (harmonicAt_const _)
    have zero:H u=0:=sub_eq_zero.mpr level
    have crit(v:ℂ)(inside':v∈ball u r)(ne:v≠u)(van:H v=0):fderiv ℝ H v=0:=by
      have same:inner ℝ n (X v)=inner ℝ n y:=sub_eq_zero.mp van
      have off:X v≠y:=by
        intro eq
        exact ne (inj 0 (mem_of_mem_nhds Vn) (sub inside').1 (mem_of_mem_nhds Un) (surfaceCartesianEquiv.symm.injective (eq.trans atY.symm)))
      have entire:=Q.a_genuine_planar_germ_at_one_of_its_values_fills_the_whole_disk bp n (inner ℝ n y) (sub inside').2 (flat _ same off)
      have eq:H=ᶠ[𝓝 v] fun _=>0:=by
        filter_upwards [isOpen_ball.mem_nhds (sub inside').2] with z hz
        exact sub_eq_zero.mpr (entire z hz)
      exact eq.fderiv_eq.trans (hasFDerivAt_const _ _).fderiv
    have little:=a_harmonic_height_with_only_critical_zeros_away_from_one_zero_is_identically_zero_on_the_disk harm (mem_ball_self rp) zero crit
    have germ:HasCenteredOriginalFlatGerm s q b l n (inner ℝ n y) (X u):=by
      refine ⟨Q,u,inside,rfl,?_⟩
      filter_upwards [ball_mem_nhds u rp] with z hz
      exact sub_eq_zero.mp (little z hz)
    exact Q.a_genuine_planar_germ_at_one_of_its_values_fills_the_whole_disk bp n (inner ℝ n y) inside germ
  · exact Q.a_genuine_planar_germ_at_one_of_its_values_fills_the_whole_disk bp n (inner ℝ n y) inside (flat _ level atY)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_true_immersed_centered_limit_disk_meeting_a_plane_covered_by_flat_germs_away_from_one_point_is_entirely_in_that_plane
