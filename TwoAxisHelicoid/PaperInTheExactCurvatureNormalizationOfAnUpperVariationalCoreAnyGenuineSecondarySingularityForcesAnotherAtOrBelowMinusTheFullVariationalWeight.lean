import TwoAxisHelicoid.PaperAnIntrinsicallyEscapingSheetInOneBoundedOwnScaleWindowOfAnUpperVariationalCurvatureCoreForcesATrueSecondarySingularityAtSignedHeightAtMostMinusTheEntireVariationalWeight
set_option maxHeartbeats 700000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- In the exact curvature normalization the mere nonemptiness of the
singular set forces a genuine singularity on the lower side, at least
the full variational weight below the normalized origin. -/
theorem any_genuine_secondary_curvature_singularity_in_the_exact_normalization_of_an_upper_variational_core_forces_a_genuine_singularity_at_or_below_minus_its_full_variational_weight
    (s:PaperSurface)(l:Ultrafilter ℕ)(finer:(l:Filter ℕ)≤atTop){a:ℕ→ℝ}(p:ℕ→s.carrier){w n:E3}{A:ℝ}
    (nz:w≠0)(Ap:0<A)(ap:∀i,0<a i)(az:Tendsto a (l:Filter ℕ) (𝓝 0)):
    let X:=fun i (u:s.carrier)=>a i • coordinateToEuclidean (s.position u)
    let κ:=fun i=>surfaceCurvatureScale (fun v=>a i • s.position v)
    let c:=fun i=>κ i (p i)
    let o:=fun i=>X i (p i)
    let h:=fun i (u:s.carrier)=>inner ℝ (X i u-o i) n
    let S:=ActualSecondaryCurvatureConcentrations s a (fun i=>(c i)⁻¹) o (l:Filter ℕ)
    Tendsto o (l:Filter ℕ) (𝓝 w)→Tendsto c (l:Filter ℕ) atTop→
    (∀M>0,∀e>0,∀ᶠ i in (l:Filter ℕ),∀u:s.carrier,HasShortPhysicalPath (X i) (p i) u (M/c i)→
      (h i u+(A-e)/c i)*κ i u≤A)→S.Nonempty→∃x∈S,inner ℝ x n≤ -A := by
  intro X κ c o h S pw grow law
  rintro ⟨y,ys⟩
  by_cases low:inner ℝ y n≤ -A
  · exact ⟨y,ys,low⟩
  let d:=inner ℝ y n+A
  have dp:0<d:=by dsimp only [d];linarith only [lt_of_not_ge low]
  let Z:=fun i (u:s.carrier)=>c i • (X i u-o i)
  have pos:= (grow.eventually_gt_atTop 0).mono fun i hi=>inv_pos.mpr hi
  obtain ⟨q,cy,hot,_⟩:=every_true_curvature_concentration_of_a_moving_secondary_zoom_is_realized_on_the_same_filter_by_actual_cores_with_growing_original_intrinsic_control s (p 0) finer ap pos ys
  have near:Tendsto (fun i=>Z i (q i)) (l:Filter ℕ) (𝓝 y):=by simpa only [inv_inv] using cy
  have product:Tendsto (fun i=>(c i)⁻¹*κ i (q i)) (l:Filter ℕ) atTop:=hot
  have height:Tendsto (fun i=>inner ℝ (Z i (q i)) n) (l:Filter ℕ) (𝓝 (inner ℝ y n)):=near.inner tendsto_const_nhds
  have eps: -A+2*(d/4)< inner ℝ y n:=by dsimp only [d] at dp ⊢;linarith only [dp]
  have window:∀ᶠ i in (l:Filter ℕ),‖Z i (q i)‖≤‖y‖+1:=(near.norm.eventually_lt_const (by linarith:‖y‖<‖y‖+1)).mono fun _ f=>f.le
  have escape(M:ℝ)(mp:0<M):∀ᶠ i in (l:Filter ℕ),¬HasShortPhysicalPath (X i) (p i) (q i) (M/c i):=by
    have ep:0<d/4:=by positivity
    filter_upwards [height.eventually_const_lt eps,product.eventually_gt_atTop (A/(d/4)),grow.eventually_gt_atTop 0,law M mp (d/4) ep] with i higher big ci aff path
    change -A+2*(d/4)< inner ℝ (c i • (X i (q i)-o i)) n at higher
    rw [real_inner_smul_left] at higher
    change -A+2*(d/4)<c i*h i (q i) at higher
    have coeff:d/4/c i≤h i (q i)+(A-d/4)/c i:=by
      apply (div_le_iff₀ ci).mpr
      rw [add_mul,div_mul_cancel₀ _ ci.ne',mul_comm (h i (q i))]
      linarith only [higher]
    have limit:=(mul_le_mul_of_nonneg_right coeff (surfaceCurvatureScale_nonnegative (fun v=>a i • s.position v) (q i))).trans (aff (q i) path)
    change A/(d/4)<(c i)⁻¹*κ i (q i) at big
    have bad:=(div_lt_iff₀ ep).mp big
    have eq:d/4/c i*κ i (q i)=((c i)⁻¹*κ i (q i))*(d/4):=by ring
    rw [eq] at limit
    exact bad.not_ge limit
  obtain ⟨_,_,use⟩:=an_intrinsically_escaping_sheet_in_one_bounded_window_at_an_upper_variational_core_forces_a_genuine_secondary_singularity_at_signed_height_at_most_minus_the_full_variational_weight (show 0<‖y‖+1 by positivity)
  obtain ⟨x,xs,below,_⟩:=use s l p q nz Ap ap az pw grow law window escape
  exact ⟨x,xs,below⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.any_genuine_secondary_curvature_singularity_in_the_exact_normalization_of_an_upper_variational_core_forces_a_genuine_singularity_at_or_below_minus_its_full_variational_weight
