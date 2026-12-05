import TwoAxisHelicoid.PaperEveryNonemptySecondarySingularSetAtAnExactUpperVariationalCoreScaleContainsOneLowerSingularityApproachableWithinEveryPrescribedDivergingNormalizedTruePathBudget
set_option maxHeartbeats 800000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- The own-scale spatial escape is forced by choosing the variational
weight only after the all-center positive-curvature successor threshold.
The weight controls all finite intrinsic windows at the same core. -/
theorem an_upper_variational_weight_below_the_uniform_positive_successor_product_forces_an_intrinsically_escaping_original_positive_sheet_in_a_fixed_spatial_window_at_the_exact_core_curvature_scale
    (s:PaperSurface)(l:Ultrafilter ℕ){a:ℕ→ℝ}(p:ℕ→s.carrier){w n:E3}{A C M ρ ε:ℝ}
    (Ap:0<A)(small:A<ε/2)(mp:0<M)(rp:0<ρ):
    let X:=fun i (u:s.carrier)=>a i • coordinateToEuclidean (s.position u)
    let κ:=fun i=>surfaceCurvatureScale (fun v=>a i • s.position v)
    let c:=fun i=>κ i (p i)
    let o:=fun i=>X i (p i)
    let h:=fun i (u:s.carrier)=>inner ℝ (X i u-o i) n
    Tendsto o (l:Filter ℕ) (𝓝 w)→Tendsto c (l:Filter ℕ) atTop→
    (∀M>0,∀e>0,∀ᶠ i in (l:Filter ℕ),∀u:s.carrier,HasShortPhysicalPath (X i) (p i) u (M/c i)→(h i u+(A-e)/c i)*κ i u≤A)→
    (∀ᶠ i in (l:Filter ℕ),∀v:s.carrier,dist (X i v) w<ρ→∀t:ℝ,0<t→t<ρ→M<t*κ i v→
      ∃q:s.carrier,dist (X i q) (X i v)<C*t ∧ t/2< inner ℝ n (X i q-X i v) ∧ inner ℝ n (X i q-X i v)<2*t ∧ ε≤t*κ i q)→
    ∃q:ℕ→s.carrier,
      (∀ᶠ i in (l:Filter ℕ),dist (X i (q i)) (o i)*c i≤C*(M+1) ∧ (M+1)/2<c i*h i (q i) ∧ ε/2<h i (q i)*κ i (q i)) ∧
      ∀K>0,∀ᶠ i in (l:Filter ℕ),¬HasShortPhysicalPath (X i) (p i) (q i) (K/c i) := by
  classical
  intro X κ c o h pw grow law successor
  let t:=fun i=>(M+1)/c i
  have tiny:Tendsto t (l:Filter ℕ) (𝓝 0):=tendsto_const_nhds.div_atTop grow
  let Pred:=fun i (q:s.carrier)=>dist (X i q) (o i)*c i≤C*(M+1) ∧ (M+1)/2<c i*h i q ∧ ε/2<h i q*κ i q
  have each:∀ᶠ i in (l:Filter ℕ),∃q,Pred i q:=by
    filter_upwards [pw.eventually (ball_mem_nhds w rp),grow.eventually_gt_atTop 0,tiny.eventually_lt_const rp,successor] with i close ci within use
    have ti:0<t i:=div_pos (by positivity) ci
    have eq:t i*c i=M+1:=div_mul_cancel₀ _ ci.ne'
    obtain ⟨q,rad,high,_,cur⟩:=use (p i) close (t i) ti within (show M<t i*c i by rw [eq];linarith)
    rw [real_inner_comm (X i q-X i (p i)) n] at high
    change t i/2<h i q at high
    have eps:0<ε:=by linarith only [Ap,small]
    have positive:0<κ i q:=pos_of_mul_pos_right (eps.trans_le cur) ti.le
    have height:=mul_lt_mul_of_pos_right high ci
    have gain:=mul_lt_mul_of_pos_right high positive
    have reach:=mul_lt_mul_of_pos_right rad ci
    refine ⟨q,?_,?_,?_⟩
    · rw [mul_assoc,eq] at reach
      exact reach.le
    · nlinarith only [height,eq]
    · nlinarith only [gain,cur]
  let q:=fun i=>if yes:∃u,Pred i u then yes.choose else p i
  have evt:∀ᶠ i in (l:Filter ℕ),Pred i (q i):=each.mono fun i yes=>by dsimp only [q];rw [dite_eq_left yes];exact yes.choose_spec
  refine ⟨q,evt,?_⟩
  intro K kp
  filter_upwards [evt,law K kp A Ap] with i good cap path
  have limited:=cap (q i) path
  rw [sub_self,zero_div,add_zero] at limited
  exact (small.trans good.2.2).not_ge limited
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.an_upper_variational_weight_below_the_uniform_positive_successor_product_forces_an_intrinsically_escaping_original_positive_sheet_in_a_fixed_spatial_window_at_the_exact_core_curvature_scale
