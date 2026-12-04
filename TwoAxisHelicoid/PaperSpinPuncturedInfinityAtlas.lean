import TwoAxisHelicoid.PaperSpinAffineInfinityInverse

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Metric Set Filter Function
open scoped Topology ContDiff Manifold

def spinBranchInfinityInverse (S : Finset ℂ) (g : ℕ) (size : S.card=2*g+1) (w : ℂ) : SpinAffineSheet S := by
  classical
  exact if h : w≠0 then ⟨spinBranchInfinityParam S g w,spinBranchInfinityParam_curve S g size w h⟩
    else ⟨(0,Complex.sqrt (spinBranchPolynomial S 0)),complex_sqrt_square _⟩

theorem spinBranchInfinityInverse_val (S : Finset ℂ) (g : ℕ) (size : S.card=2*g+1) (w : ℂ) (nw : w≠0) :
    (spinBranchInfinityInverse S g size w).val=spinBranchInfinityParam S g w := by simp [spinBranchInfinityInverse,nw]

/-- The reciprocal base disk pulls back to exactly one punctured w-disk
on the curve. The actual forward and inverse maps are holomorphic. -/
theorem spinBranch_infinity_atlas (S : Finset ℂ) (g : ℕ) (size : S.card=2*g+1) :
    ∃ (r c : ℝ) (B : SpinAffineChart S),0<r ∧ 0<c ∧
      B.chart.source={q | c<‖q.val.1‖} ∧ B.chart.target=ball (0:ℂ) r \ {0} ∧
      (∀ q,B.chart q=spinBranchInfinityRead S g q.val) ∧
      (∀ w,B.chart.symm w=spinBranchInfinityInverse S g size w) ∧
      (∀ q∈B.chart.source,(B.chart q)^2=q.val.1⁻¹) := by
  classical
  let v := spinBranchInfinityRoot S
  have z1 : v 0=1 := by simp [v,spinBranchInfinityRoot,spinBranchReciprocal_zero]
  have nb := (spinBranchAnalyticUnits_open v).mem_nhds (show 0∈spinBranchAnalyticUnits v from ⟨spinBranchInfinityRoot_analytic S,z1.trans_ne one_ne_zero⟩)
  obtain ⟨δ,pos,small⟩ := Metric.mem_nhds_iff.mp nb
  let r := Real.sqrt δ
  have rp : 0<r := Real.sqrt_pos.mpr pos
  have rr : r^2=δ := Real.sq_sqrt pos.le
  let c := δ⁻¹
  have cp : 0<c := inv_pos.mpr pos
  let src := {q : SpinAffineSheet S | c<‖q.val.1‖}
  let tgt := ball (0:ℂ) r \ {0}
  have good (q : SpinAffineSheet S) (h : q∈src) : q.val.1≠0 ∧ q.val.1⁻¹∈spinBranchAnalyticUnits v := by
    have big : δ⁻¹<‖q.val.1‖ := h
    refine ⟨norm_pos_iff.mp (cp.trans h),small ?_⟩
    rw [mem_ball_zero_iff,norm_inv]
    exact inv_lt_of_inv_lt₀ pos big
  have ctrl (q : SpinAffineSheet S) (h : q∈src) := spinBranchInfinityRead_formula S g size q (good q h).1 (good q h).2.2
  let read := spinBranchInfinityRead S g
  let inv := spinBranchInfinityInverse S g size
  have invNorm (w : ℂ) (hw : w∈tgt) : c<‖(w^2)⁻¹‖ := by
    have hn : w≠0 := hw.2
    have hp := pow_pos (norm_pos_iff.mpr hn) 2
    have lt := mem_ball_zero_iff.mp hw.1
    have hδ : ‖w‖^2 < δ := by nlinarith [norm_nonneg w]
    rw [norm_inv,norm_pow]
    exact (inv_lt_inv₀ pos hp).mpr hδ
  have forward (q : SpinAffineSheet S) (h : q∈src) : read q.val∈tgt := by
    obtain ⟨_,nw,eq,_⟩ := ctrl q h
    have smallNorm := congrArg norm eq
    rw [norm_pow,norm_inv] at smallNorm
    have bound : ‖q.val.1‖⁻¹<δ := inv_lt_of_inv_lt₀ pos h
    exact ⟨mem_ball_zero_iff.mpr (by change ‖spinBranchInfinityRead S g q.val‖<r; nlinarith [norm_nonneg (spinBranchInfinityRead S g q.val)]),nw⟩
  have backward (w : ℂ) (h : w∈tgt) : inv w∈src := by
    change c<‖(spinBranchInfinityInverse S g size w).val.1‖
    rw [spinBranchInfinityInverse_val _ _ _ _ h.2]
    exact invNorm w h
  have read_hol (q : SpinAffineSheet S) (hq : q∈src) : AnalyticAt ℂ read q.val := by
    have fst := (ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt q.val
    have snd := (ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt q.val
    have first : AnalyticAt ℂ (fun p : ℂ × ℂ=>p.1⁻¹) q.val := fst.inv (good q hq).1
    exact ((((good q hq).2.1).comp (f:=fun p : ℂ × ℂ=>p.1⁻¹) first).mul (fst.pow g)).div snd (ctrl q hq).1
  have inv_hol (w : ℂ) (hw : w∈tgt) : AnalyticAt ℂ (fun z=>(inv z).val) w := by
    have hn : w≠0 := hw.2
    have base : w^2∈spinBranchAnalyticUnits v := small (mem_ball_zero_iff.mpr (by
      rw [norm_pow]; have lt := mem_ball_zero_iff.mp hw.1; nlinarith [norm_nonneg w]))
    have sq : AnalyticAt ℂ (fun z : ℂ=>z^2) w := by fun_prop
    have pair := (sq.inv (pow_ne_zero 2 hn)).prod ((base.1.comp (f:=fun z : ℂ=>z^2) sq).div (analyticAt_id.pow (2*g+1)) (pow_ne_zero _ hn))
    apply pair.congr
    exact (eventually_ne_nhds hn).mono fun z nz=>(spinBranchInfinityInverse_val S g size z nz).symm
  let d : OpenPartialHomeomorph (SpinAffineSheet S) ℂ :=
    { toFun := fun q=>read q.val
      invFun := inv
      source := src
      target := tgt
      map_source' := forward
      map_target' := backward
      left_inv' := by
        intro q h
        apply Subtype.ext
        exact (spinBranchInfinityInverse_val _ _ _ _ (ctrl q h).2.1).trans (ctrl q h).2.2.2
      right_inv' := by
        intro w hw
        change read (spinBranchInfinityInverse S g size w).val=w
        rw [spinBranchInfinityInverse_val _ _ _ _ hw.2]
        have facts := (good (inv w) (backward w hw)).2.2
        have ieq := spinBranchInfinityInverse_val S g size w hw.2
        change v ((spinBranchInfinityInverse S g size w).val.1)⁻¹≠0 at facts
        rw [ieq] at facts
        exact spinBranchInfinityRead_param S g w hw.2 (by simpa [spinBranchInfinityParam] using facts)
      open_source := isOpen_lt continuous_const ((continuous_fst.comp continuous_subtype_val).norm)
      open_target := isOpen_ball.sdiff isClosed_singleton
      continuousOn_toFun := fun q h=>((read_hol q h).continuousAt.comp (f:=Subtype.val) continuous_subtype_val.continuousAt).continuousWithinAt
      continuousOn_invFun := fun w h=>tendsto_subtype_rng.mpr (inv_hol w h).continuousAt.continuousWithinAt }
  exact ⟨r,c,⟨d,read,fun _ _=>rfl,read_hol,inv_hol⟩,rp,cp,rfl,rfl,fun _=>rfl,fun _=>rfl,fun q h=>(ctrl q h).2.2.1⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinBranch_infinity_atlas

