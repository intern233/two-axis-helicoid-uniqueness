import TwoAxisHelicoid.PaperFilledLogCoverStability
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Connected

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Function Metric Topology MeasureTheory
open scoped Topology ContDiff

theorem parameter_ball_sdiff_countable (c:ℂ) {r:ℝ} (rp:0<r) {T:Set ℂ} (count:T.Countable) :
    IsPathConnected (ball c r \ T) := by
  let e:OpenPartialHomeomorph ℂ ℂ:=OpenPartialHomeomorph.univBall c r
  have src:e.source=univ:=OpenPartialHomeomorph.univBall_source _ _
  have tar:e.target=ball c r:=OpenPartialHomeomorph.univBall_target c rp
  have inj:Injective e:=fun _ _ h=>e.injOn (src ▸ mem_univ _) (src ▸ mem_univ _) h
  have image:e '' ((e ⁻¹' T)ᶜ)=ball c r \ T:=by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact ⟨tar ▸ e.map_source (src ▸ mem_univ w),hw⟩
    · rintro ⟨hz,ht⟩
      have back:=e.right_inv (show z∈e.target from tar ▸ hz)
      exact ⟨e.symm z,fun h=>ht (back ▸ h),back⟩
  have rank:1<Module.rank ℝ ℂ:=Module.one_lt_rank_of_one_lt_finrank (by rw [Complex.finrank_real_complex]; decide)
  rw [←image]
  exact ((count.preimage inj).isPathConnected_compl_of_one_lt_rank rank).image'
    (OpenPartialHomeomorph.continuous_univBall c r).continuousOn

/-- A compact negative Jacobi test on a disk with locally finitely many
marked parameter points gives a negative test on one genuinely connected
open subdomain avoiding all the marked points. -/
theorem filled_disk_negative_test_avoids_punctures {c:ℂ} {R:ℝ} (rp:0<R) (T:Set ℂ) (P:ℂ→ℝ)
    (cp:ContinuousOn P (ball c R))
    (finite:∀ K:Set ℂ,IsCompact K → K⊆ball c R → (K∩T).Finite)
    (φ:ℂ→ℝ) (sf:ContDiff ℝ ∞ φ) (cf:HasCompactSupport φ) (sub:tsupport φ⊆ball c R)
    (neg:(∫ z,planeGradientSq φ z-P z*(φ z)^2)<0) :
    ∃ U:Set ℂ,IsOpen U ∧ IsPathConnected U ∧ U⊆ball c R \ T ∧
      ∃ ψ:ℂ→ℝ,ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ⊆U ∧
        (∫ z,planeGradientSq ψ z-P z*(ψ z)^2)<0 := by
  classical
  obtain ⟨r,positive,below,supp⟩:∃ r:ℝ,0<r ∧ r<R ∧ tsupport φ⊆ball c r:=by
    rcases (tsupport φ).eq_empty_or_nonempty with empty|ne
    · refine ⟨R/2,by positivity,by linarith,?_⟩
      rw [empty]
      exact empty_subset _
    obtain ⟨q,hq,extreme⟩:=cf.exists_isMaxOn ne (show ContinuousOn (fun z:ℂ=>dist z c) (tsupport φ) from (continuous_id.dist continuous_const).continuousOn)
    have sm:dist q c<R:=sub hq
    obtain ⟨r,low,hr⟩:=exists_between sm
    exact ⟨r,dist_nonneg.trans_lt low,hr,fun z hz=>(extreme hz).trans_lt low⟩
  let F:Finset ℂ:=(finite (closedBall c r) (isCompact_closedBall c r) (closedBall_subset_ball below)).toFinset
  let U:=ball c r \ (↑F:Set ℂ)
  have ub:U⊆ball c R \ T:=by
    rintro z ⟨hz,off⟩
    refine ⟨ball_subset_ball below.le hz,fun h=>off ?_⟩
    exact (by simpa [F] using (show z∈closedBall c r ∩ T from ⟨ball_subset_closedBall hz,h⟩))
  refine ⟨U,isOpen_ball.sdiff F.finite_toSet.isClosed,parameter_ball_sdiff_countable c positive F.finite_toSet.countable,ub,?_⟩
  by_contra absent
  apply neg.not_ge
  apply plane_jacobi_stability_fill_finset F isOpen_ball P (cp.mono (ball_subset_ball below.le)) _ φ sf cf supp
  intro ψ smooth compact support
  exact le_of_not_gt (fun h=>absent ⟨ψ,smooth,compact,support,h⟩)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.parameter_ball_sdiff_countable
#print axioms TwoAxisHelicoid.Paper.filled_disk_negative_test_avoids_punctures
