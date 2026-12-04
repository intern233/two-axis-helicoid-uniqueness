import TwoAxisHelicoid.PaperRawRegularUniformLeafDisks
import TwoAxisHelicoid.PositiveHarmonicDiskGradient
import Mathlib.Analysis.Calculus.LineDeriv.Basic

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Topology Metric Manifold InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

private theorem derivative_lower_of_disk_chords {Y:ℂ→E3} {D:ℂ→L[ℝ]E3}
    (der:HasFDerivAt Y D 0) {c r:ℝ} (rp:0<r)
    (lower:∀ w∈ball (0:ℂ) r,c*‖w‖≤‖Y w-Y 0‖) (v:ℂ) :
    c*‖v‖≤‖D v‖ := by
  have limit:=((der.hasLineDerivAt v).tendsto_slope_zero_right).norm
  apply le_of_tendsto_of_tendsto (f:=fun _ : ℝ=>c*‖v‖) tendsto_const_nhds limit
  have near:(fun t:ℝ=>t • v) ⁻¹' ball (0:ℂ) r ∈ 𝓝[>] 0 := by
    apply nhdsWithin_le_nhds
    have cont:Continuous (fun t:ℝ=>t • v):=continuous_id.smul continuous_const
    exact cont.continuousAt.preimage_mem_nhds (by simpa using ball_mem_nhds (0:ℂ) rp)
  filter_upwards [near,self_mem_nhdsWithin] with t small tp
  have pos:0<t:=tp
  have bd:=lower (t • v) small
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos pos] at bd
  rw [zero_add,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos),←div_eq_inv_mul]
  apply (le_div_iff₀ pos).mpr
  linarith only [show c*‖v‖*t=c*(t*‖v‖) by ring,bd]

/-- Near every regular ambient point, on every leaf confined to a strict
halfspace, the physical differential of its height is bounded by that height
times a fixed constant. The same constant works for all nearby leaves
and all supporting directions. -/
theorem BlowdownRegularAtlas.uniform_one_sided_leaf_height_slope
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) {S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L) {x:E3} (ns:x∉S)
    (regular:∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ y∈L,∀ V∈𝓝 y,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ y∉L,∃ V∈𝓝 y,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V) :
    ∃ η C:ℝ,0<η ∧ 0<C ∧ ∀ y∈L \ S,dist y x<η → ∀ m:E3,
      (∀ q∈A.leaf y,0 < inner ℝ q m) → ∀ u∈A.tangentPlane y,
      |inner ℝ (coordinateToEuclidean u) m|≤C*(inner ℝ y m)*‖coordinateToEuclidean u‖ := by
  obtain ⟨η,d,c,_,ep,dp,domain,cp,_,disks⟩:=raw_regular_leaves_have_uniform_embedded_closed_disks finer A ns regular hits outside
  let C:=4/d/c
  have Cpos:0<C:=by dsimp [C];positivity
  refine ⟨η,C,ep,Cpos,?_⟩
  intro y reg near m pos u mem
  obtain ⟨Q,_,contained,chord,_⟩:=disks y reg.1 near
  have zero:(0:ℂ)∈ball 0 (1/4096):=mem_ball_self (by norm_num)
  rw [←A.tangentPlane_eq_of_patch reg Q zero Q.center] at mem
  obtain ⟨w,rfl⟩:=mem
  let Y:=coordinateToEuclidean ∘ Q.position
  let F:=coordinateToEuclidean.comp (fderiv ℝ Q.position 0)
  have dy:HasFDerivAt Y F 0:=coordinateToEuclidean.hasFDerivAt.comp 0 (Q.analytic 0 zero).differentiableAt.hasFDerivAt
  have start:Y 0=y:=Q.center
  have dw:c*‖w‖≤‖F w‖:=derivative_lower_of_disk_chords dy dp (by
    intro z hz
    simpa only [dist_eq_norm,sub_zero,Y,comp_apply] using (chord z (ball_subset_closedBall hz) 0 (mem_closedBall_self dp.le)).1) w
  let T:=innerSL ℝ m
  have action (v:E3):T v=inner ℝ v m :=by change inner ℝ m v=inner ℝ v m;exact real_inner_comm _ _
  let h:=T ∘ Y
  have harm:HarmonicOnNhd h (ball 0 d) := fun z hz=>((Q.harmonic z (ball_subset_ball domain.le hz)).comp_CLM coordinateToEuclidean).comp_CLM T
  have hgt:0<h 0:=by change 0<T (Y 0);rw [action,start];exact pos y (A.mem_leaf_self y)
  have slope:=positive_harmonic_disk_gradient dp harm hgt (by
    intro z hz
    change 0≤T (Y z)
    rw [action]
    exact (pos _ (contained z (ball_subset_closedBall hz))).le) w
  have dh:HasFDerivAt h (T.comp F) 0:=T.hasFDerivAt.comp 0 dy
  rw [dh.fderiv] at slope
  change |inner ℝ (F w) m|≤C*(inner ℝ y m)*‖F w‖
  have ht:h 0=inner ℝ y m:=by change T (Y 0)=_;rw [action,start]
  have bd:|inner ℝ (F w) m|≤(4*(inner ℝ y m)/d)*‖w‖:=by
    simpa only [ContinuousLinearMap.comp_apply,action,Real.norm_eq_abs,ht] using slope
  apply bd.trans
  have hC : 4*(inner ℝ y m)/d = (C*(inner ℝ y m))*c:=by dsimp [C];field_simp
  rw [hC,mul_assoc]
  exact mul_le_mul_of_nonneg_left dw (mul_nonneg Cpos.le (pos y (A.mem_leaf_self y)).le)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.uniform_one_sided_leaf_height_slope
