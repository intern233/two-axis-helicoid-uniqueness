import TwoAxisHelicoid.PaperTheEntirePointedSpatialTraceContainsAnActualHarmonicMinimalImmersionOfUnitCurvatureAtTheMarkedOrigin
import TwoAxisHelicoid.PaperNormalizedFlatLeafChartAffine
import TwoAxisHelicoid.PaperIntrinsicConicalLimitHalfspace
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- A centered patch with nonzero analytic Gauss derivative has positive height in every
prescribed unit direction in every spatial neighborhood of its center. -/
theorem a_nonconstant_normalized_gauss_immersion_crosses_every_plane_near_its_center
    {D:ℝ}(dp:0<D)(X:ℂ→Fin 3→ℝ)(g:ℂ→ℂ)(at0:X 0=0)
    (ag:AnalyticOnNhd ℂ g (ball 0 D))(nonflat:deriv g 0≠0)(hx:HarmonicOnNhd X (ball 0 D))
    (dx:∀z∈ball (0:ℂ) D,HasFDerivAt X (nullRealDerivative (finiteGaussTriple (g z) 1)) z)
    (m:E3)(unit:‖m‖=1)(r:ℝ)(rp:0<r):
    ∃z∈ball (0:ℂ) D,‖coordinateToEuclidean (X z)‖<r ∧ 0 < inner ℝ (coordinateToEuclidean (X z)) m:=by
  let H:=coordinateToEuclidean ∘ X
  have base:(0:ℂ)∈ball 0 D:=mem_ball_self dp
  have h0:H 0=0:=by simp [H,at0]
  have cont:ContinuousAt H 0:=coordinateToEuclidean.continuous.continuousAt.comp (dx 0 base).continuousAt
  have close:∀ᶠ z in 𝓝 (0:ℂ),H z∈ball 0 r:=cont.eventually (h0 ▸ ball_mem_nhds (0:E3) rp)
  obtain ⟨ρ,pos,small⟩:=Metric.mem_nhds_iff.mp (Filter.inter_mem (isOpen_ball.mem_nhds base) close)
  by_contra! fail
  have flat:=harmonic_physical_disk_at_halfspace_contact H (m:=m) pos
    (fun z hz=>(hx z (small hz).1).comp_CLM coordinateToEuclidean) h0
    (fun z hz=>fail z (small hz).1 (mem_ball_zero_iff.mp (small hz).2))
  let T: (Fin 3→ℝ)→L[ℝ]ℝ:=(innerSL ℝ m).comp coordinateToEuclidean
  have orth:∀ᶠ z in 𝓝 (0:ℂ),∀v:ℂ,inner ℝ (coordinateToEuclidean (nullRealDerivative (finiteGaussTriple (g z) 1) v)) m=0:=by
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) pos] with z hz
    have germ:T ∘ X=ᶠ[𝓝 z] fun _=>0:=by
      filter_upwards [isOpen_ball.mem_nhds hz] with v hv
      simpa only [T,comp_apply,ContinuousLinearMap.comp_apply,innerSL_apply_apply,real_inner_comm m] using (show inner ℝ (coordinateToEuclidean (X v)) m=0 from flat v hv)
    have der:=T.hasFDerivAt.comp z (dx z (small hz).1)
    have eq:T.comp (nullRealDerivative (finiteGaussTriple (g z) 1))=0:=
      der.unique ((hasFDerivAt_const (0:ℝ) z).congr_of_eventuallyEq germ)
    intro v
    have atv:=congrArg (fun A:ℂ→L[ℝ]ℝ=>A v) eq
    simpa only [T,ContinuousLinearMap.comp_apply,innerSL_apply_apply,_root_.zero_apply,real_inner_comm m] using atv
  have gc:=analytic_normalized_gauss_constant_of_flat_germ dp ag unit orth
  have germ:g=ᶠ[𝓝 (0:ℂ)] fun _=>g 0:=by
    filter_upwards [isOpen_ball.mem_nhds base] with z hz
    exact gc hz
  exact nonflat (germ.deriv_eq.trans (deriv_const _ _))

/-- Every fixed spatial window of a curvature-normalized whole material trace crosses the
positive open halfspace of every unit direction. Applying the result to the negative
normal gives the other side on the same trace. -/
theorem the_full_trace_of_a_pointed_unit_curvature_original_blowup_crosses_every_oriented_plane_at_the_center_in_each_window
    (s:PaperSurface)(l:Ultrafilter ℕ)(q:ℕ→s.carrier)(b:ℕ→ℝ)(bp:∀i,0<b i)
    (unit:∀i,surfaceCurvatureScale (centeredCurvatureDilation s.position (q i) (b i)) (q i)=1)
    (bounded:∀ᶠ i in (l:Filter ℕ),∀w:s.carrier,‖coordinateToEuclidean
      (centeredCurvatureDilation s.position (q i) (b i) w)‖≤1 →
      surfaceCurvatureScale (centeredCurvatureDilation s.position (q i) (b i)) w≤2)
    (m:E3)(unitM:‖m‖=1)(r:ℝ)(rp:0<r):
    let Z:=fun i=>coordinateToEuclidean ∘ centeredCurvatureDilation s.position (q i) (b i)
    ∃y∈materialSetTrace l (fun i=>range (Z i)),‖y‖<r ∧ 0 < inner ℝ y m:=by
  obtain ⟨X,g,at0,ag,_,hx,exactcur,dx⟩:=every_locally_curvature_bounded_pointed_unit_curvature_original_sequence_has_a_genuine_harmonic_disk_of_unit_center_curvature_in_its_whole_trace s l q b bp unit bounded
  have nonflat:deriv g 0≠0:=by
    intro zero
    rw [zero,norm_zero,mul_zero] at exactcur
    nlinarith [normSq_nonneg (g 0),sq_nonneg (normSq (g 0))]
  obtain ⟨z,hz,close,side⟩:=a_nonconstant_normalized_gauss_immersion_crosses_every_plane_near_its_center (by norm_num) X g at0 ag nonflat hx (fun z hz=>(dx z hz).2.1) m unitM r rp
  exact ⟨_,(dx z hz).1,close,side⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_nonconstant_normalized_gauss_immersion_crosses_every_plane_near_its_center
#print axioms TwoAxisHelicoid.Paper.the_full_trace_of_a_pointed_unit_curvature_original_blowup_crosses_every_oriented_plane_at_the_center_in_each_window
