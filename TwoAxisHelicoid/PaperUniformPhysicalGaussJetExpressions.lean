import TwoAxisHelicoid.PaperControlledPhysicalGaussCharts

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Filter Metric Topology
open scoped Topology ContDiff

/-- Every fixed smooth expression in the real Gauss coordinates and
the physical position has all derivatives uniformly controlled on one
smaller disk. The domain is the physical positive halfspace. -/
theorem controlled_gauss_patches_bound_all_smooth_expressions {a c:ℝ} (ap:0<a) (cp:0<c)
    (T:E3→L[ℝ]ℝ) (unit:‖T‖≤1) (B:ℝ) :
    ∃ δ:ℝ,0<δ ∧ δ<1/8192 ∧
      ∀ {V:Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (f:ℂ×E3→V),
      ContDiffOn ℝ ∞ f {q:ℂ×E3|0<T q.2} →
      ∀ n:ℕ,∃ M:ℝ,∀ P:PhysicalGaussPatch a,c≤T (P.W 0) → ‖P.W 0‖≤B →
        ∀ z∈closedBall (0:ℂ) (δ/2),‖iteratedFDeriv ℝ n (fun w=>f (P.G w,P.W w)) z‖≤M := by
  obtain ⟨δ,dp,small,control⟩:=controlled_physical_gauss_subdisk ap cp T unit
  let A:Type:={P:PhysicalGaussPatch a // c≤T (P.W 0) ∧ ‖P.W 0‖≤B}
  let U:=ball (0:ℂ) δ
  let J:=closedBall (0:ℂ) (δ/2)
  let H:Set (ℂ×E3):={q|0<T q.2}
  let C:=closedBall (0:ℂ) 6 ×ˢ (closedBall (0:E3) (B+c/2) ∩ {v:E3|c/2≤T v})
  let u (i:A) (z:ℂ):ℂ×E3:=(i.1.G z,i.1.W z)
  have ji:J⊆U:=closedBall_subset_ball (half_lt_self dp)
  have full:U⊆ball (0:ℂ) (1/4096):=ball_subset_ball (by linarith only [small])
  have cb:IsCompact C:=(isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const T.continuous))
  have ch:C⊆H:=fun q hq=>(half_pos cp).trans_le hq.2.2
  have pos (i:A) (z:ℂ) (hz:z∈U):u i z∈H:=(half_pos cp).trans_le (control i.1 i.2.1 z (ball_subset_closedBall hz)).2
  have smooth (i:A):ContDiffOn ℝ ∞ (u i) U:=by
    have ag:ContDiffOn ℝ ∞ i.1.G U:=fun z hz=>
      ((show ContDiffAt ℂ ∞ i.1.G z from (i.1.analytic z (full hz)).contDiffAt).restrict_scalars ℝ).contDiffWithinAt
    exact ag.prodMk (i.1.smooth.mono full)
  have ub (i:A) (z:ℂ) (hz:z∈J):u i z∈C:=by
    have est:=control i.1 i.2.1 z (ball_subset_closedBall (ji hz))
    refine ⟨mem_closedBall_zero_iff.mpr (i.1.bounded z (full (ji hz))),?_,est.2⟩
    change dist (i.1.W z) 0≤B+c/2
    have d0:dist (i.1.W 0) 0≤B:=by simpa only [dist_zero_right] using i.2.2
    linarith only [dist_triangle (i.1.W z) (i.1.W 0) 0,est.1,d0]
  have jets(n:ℕ):∃D:ℝ,∀ i z,z∈J → ‖iteratedFDeriv ℝ n (u i) z‖≤D:=by
    cases n with
    | zero=>
      refine ⟨max 6 (B+c/2),?_⟩
      intro i z hz
      rw [norm_iteratedFDeriv_zero]
      exact max_le_max (mem_closedBall_zero_iff.mp (ub i z hz).1) (mem_closedBall_zero_iff.mp (ub i z hz).2.1)
    | succ n=>
      obtain ⟨M,ok⟩:=physical_gauss_patches_uniform_joint_positive_jets (a:=a) n
      exact ⟨M,fun i z hz=>ok i.1 z (closedBall_subset_closedBall (by linarith only [small,dp]) hz)⟩
  refine ⟨δ,dp,small,?_⟩
  intro V _ _ f sf n
  obtain ⟨M,all⟩:=uniform_real_jets_compact_smooth_composition u f isOpen_ball ji
    (show IsOpen H from isOpen_lt continuous_const (T.continuous.comp continuous_snd)) cb ch sf smooth
    (fun i z hz=>pos i z hz) (fun i z hz=>ub i z hz) jets n
  exact ⟨M,fun P lower upper z hz=>all ⟨P,lower,upper⟩ z hz⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.controlled_gauss_patches_bound_all_smooth_expressions
