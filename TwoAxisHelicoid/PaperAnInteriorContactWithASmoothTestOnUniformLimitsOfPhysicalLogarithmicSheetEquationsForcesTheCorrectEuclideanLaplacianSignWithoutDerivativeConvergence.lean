import TwoAxisHelicoid.PaperTheActualLocalLinearizedPhysicalOperatorsOnMovingLogarithmicChartsConvergeOnEveryFixedSmoothTestToItsGenuineEuclideanLaplacian
import TwoAxisHelicoid.PaperParabolicOperatorLinearity
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace Laplacian
open scoped Topology ContDiff
theorem a_strict_interior_excess_over_the_whole_boundary_for_a_uniform_limit_of_nearly_euclidean_sheet_equations_forces_a_genuine_interior_contact_where_the_test_laplacian_is_nonnegative
    (l:Ultrafilter ℕ)(c:ℂ){r:ℝ}(_rp:0<r)(f:ℕ→ℂ→ℝ)(u φ:ℂ→ℝ)
    (a:ℕ→ℂ→Fin 2→Fin 2→ℝ)(b:ℕ→ℂ→Fin 2→ℝ):
    let K:=closedBall c r
    ContinuousOn u K → ContinuousOn φ K → (∀z∈ball c r,ContDiffAt ℝ 2 φ z) →
    (∀ᶠ i in (l:Filter ℕ),ContinuousOn (f i) K ∧ ∀z∈ball c r,ContDiffAt ℝ 2 (f i) z ∧ parabolicOp (a i) (b i) (f i) z=0) →
    (∀ε>0,∀ᶠ i in (l:Filter ℕ),∀z∈K,|f i z-u z|<ε) →
    (∀q:ℕ→ℂ,∀z∈ball c r,Tendsto q (l:Filter ℕ) (𝓝 z) →
      (∀i j,Tendsto (fun t=>a t (q t) i j) (l:Filter ℕ) (𝓝 (if i=j then 1 else 0))) ∧
      ∀i,Tendsto (fun t=>b t (q t) i) (l:Filter ℕ) (𝓝 0)) →
    ∀p∈K,(∀w∈sphere c r,u w-φ w<u p-φ p) →
    ∃q∈ball c r,u p-φ p≤u q-φ q ∧ 0≤(Δ φ) q:=by
  classical
  intro K cu cv sv field uniform coeff p hp strict
  let g(i:ℕ)(z:ℂ):=f i z-φ z
  let q(i:ℕ):ℂ:=if e:∃x∈K,IsMaxOn (g i) K x then e.choose else c
  have maxq:∀ᶠ i in (l:Filter ℕ),q i∈K ∧ IsMaxOn (g i) K (q i):=by
    filter_upwards [field] with i valid
    have ex:∃x∈K,IsMaxOn (g i) K x:=(isCompact_closedBall c r).exists_isMaxOn ⟨p,hp⟩ (valid.1.sub cv)
    simpa only [q,dite_eq_left ex] using ex.choose_spec
  have qK:∀ᶠ i in (l:Filter ℕ),q i∈K:=maxq.mono (fun _ h=>h.1)
  obtain ⟨z,zk,qz⟩:=(isCompact_closedBall c r).ultrafilter_le_nhds' (l.map q) qK
  have qt:Tendsto q (l:Filter ℕ) (𝓝 z):=qz
  have within:Tendsto q (l:Filter ℕ) (𝓝[K] z):=tendsto_nhdsWithin_iff.mpr ⟨qt,qK⟩
  have mc:Tendsto (fun i=>f i (q i)-u (q i)) (l:Filter ℕ) (𝓝 0):=by
    apply Metric.tendsto_nhds.mpr
    intro ε ep
    filter_upwards [uniform ε ep,qK] with i bound qi
    simpa only [Real.dist_eq,sub_zero] using bound (q i) qi
  have fu:Tendsto (fun i=>f i (q i)) (l:Filter ℕ) (𝓝 (u z)):=by
    simpa only [Function.comp_apply,sub_add_cancel,zero_add] using mc.add ((cu z zk).tendsto.comp within)
  have fp:Tendsto (fun i=>f i p) (l:Filter ℕ) (𝓝 (u p)):=Metric.tendsto_nhds.mpr fun ε ep=>(uniform ε ep).mono (fun i bound=>by simpa only [Real.dist_eq] using bound p hp)
  have peak:u p-φ p≤u z-φ z:=le_of_tendsto_of_tendsto (fp.sub_const (φ p)) (fu.sub ((cv z zk).tendsto.comp within)) (maxq.mono (fun i h=>h.2 hp))
  have iz:z∈ball c r:=by
    rcases (mem_closedBall.mp zk).lt_or_eq with lt|eq
    · exact lt
    · exact False.elim (peak.not_gt (strict z eq))
  have interior:∀ᶠ i in (l:Filter ℕ),q i∈ball c r:=qt (isOpen_ball.mem_nhds iz)
  obtain ⟨pa,pb⟩:=coeff q z iz qt
  have close:∀ᶠ i in (l:Filter ℕ),∀v w:Fin 2,|a i (q i) v w-(if v=w then 1 else 0)|≤1/4:=by
    apply eventually_all.mpr;intro v;apply eventually_all.mpr;intro w
    exact ((Metric.tendsto_nhds.mp (pa v w)) (1/4) (by norm_num)).mono (fun i h=>by simpa only [Real.dist_eq] using h.le)
  have opnon:∀ᶠ i in (l:Filter ℕ),0≤parabolicOp (a i) (b i) φ (q i):=by
    filter_upwards [maxq,interior,field,close] with i maxat qi fi pin
    have localMax:IsLocalMax (g i) (q i):=maxat.2.isLocalMax (closedBall_mem_nhds_of_mem qi)
    have bound:=parabolicOp_at_maximum (a i) (b i) ((fi.2 _ qi).1.sub (sv _ qi)) localMax pin
    have law:=parabolicOp_linear_sub (a i) (b i) 1 (fi.2 _ qi).1 (sv _ qi)
    simp only [one_mul] at law
    change parabolicOp (a i) (b i) (fun x=>f i x-φ x) (q i)≤0 at bound
    rw [law,(fi.2 _ qi).2] at bound
    linarith
  exact ⟨z,iz,peak,ge_of_tendsto (any_sequence_of_normalized_real_logarithmic_sheet_operators_with_principal_matrix_tending_to_identity_and_drift_tending_to_zero_converges_on_smooth_tests_at_moving_material_marks_to_the_true_euclidean_laplacian _ q qt a b pa pb (sv _ iz)) opnon⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_strict_interior_excess_over_the_whole_boundary_for_a_uniform_limit_of_nearly_euclidean_sheet_equations_forces_a_genuine_interior_contact_where_the_test_laplacian_is_nonnegative
