import TwoAxisHelicoid.PaperHeightLevelDomains
import TwoAxisHelicoid.OrientedSpatialPoleFrame

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Matrix Complex
open scoped Topology Matrix

private theorem no_local_max_le_cocompact_limit {X : Type*} [TopologicalSpace X]
    {u : X → ℝ} (c : Continuous u) (mx : ∀ x, ¬ IsLocalMax u x) {b : ℝ}
    (t : Tendsto u (cocompact X) (𝓝 b)) (p : X) : u p ≤ b := by
  by_contra! gt
  obtain ⟨K,ck,inc⟩ := mem_cocompact.mp (t.eventually (gt_mem_nhds gt))
  have pin : p∈K := by by_contra hn; exact (lt_irrefl (u p)) (inc hn)
  obtain ⟨q,qk,peak⟩ := ck.exists_isMaxOn ⟨p,pin⟩ c.continuousOn
  apply mx q
  apply Filter.Eventually.of_forall
  intro x
  by_cases hx : x∈K
  · exact peak hx
  · exact (inc hx).le.trans (peak pin)

/-- No ambient horizontal unit projection of a raw paper surface can have a
finite limit at the unique end, since neither sign has a local maximum. -/
theorem PaperSurface.no_finite_horizontal_projection (s : PaperSurface) {a b : ℝ}
    (unit : a^2+b^2=1) (l : ℝ) :
    ¬ Tendsto (fun p : s.carrier => a*s.position p 0+b*s.position p 1) (cocompact s.carrier) (𝓝 l) := by
  have frame (x y : ℝ) (u : x^2+y^2=1) : ∃ F : HelicoidSpatialFrame,
      ∀ p : Fin 3 → ℝ, F.homeo p 2 = x*p 0+y*p 1 := by
    let A : Fin 3 → ℝ := ![0,0,1]
    let B : Fin 3 → ℝ := ![y,-x,0]
    have aa : A ⬝ᵥ A = 1 := by simp [A,dotProduct,Fin.sum_univ_succ]
    have bb : B ⬝ᵥ B = 1 := by
      simp [B,dotProduct,Fin.sum_univ_succ]
      nlinarith [u]
    have ab : A ⬝ᵥ B = 0 := by simp [A,B,dotProduct,Fin.sum_univ_succ]
    obtain ⟨T,orth,_,last⟩ := oriented_frame_with_last_normal A B aa bb ab
    refine ⟨⟨T,orth,0⟩,fun p => ?_⟩
    change (0+T p : Fin 3 → ℝ) 2 = _
    rw [zero_add,last]
    simp [A,B,crossProduct,dotProduct,Fin.sum_univ_succ]
  intro limit
  let h := fun p : s.carrier => a*s.position p 0+b*s.position p 1
  have nh (x y : ℝ) (u : x^2+y^2=1) (p : s.carrier) :
      ¬ IsLocalMax (fun v : s.carrier => x*s.position v 0+y*s.position v 1) p := by
    obtain ⟨F,e⟩ := frame x y u
    simpa only [e] using s.frame_height_no_local_max F p
  have c : Continuous h := (continuous_const.mul ((continuous_apply 0).comp s.closedEmbedding.continuous)).add
    (continuous_const.mul ((continuous_apply 1).comp s.closedEmbedding.continuous))
  have m : ∀ p : s.carrier, ¬ IsLocalMax h p := nh a b unit
  have nm : ∀ p : s.carrier, ¬ IsLocalMax (fun v => -h v) p := by
    intro p
    simpa only [h,neg_mul,neg_add_rev,add_comm] using nh (-a) (-b) (by simpa using unit) p
  let _ := punctured_torus_is_path_connected s.modelTorus
  obtain ⟨p0⟩ := (inferInstance : Nonempty (PuncturedPeriodTorus s.modelTorus))
  let p := s.topologicalType.symm p0
  apply m p
  apply Filter.Eventually.of_forall
  intro x
  have xx := no_local_max_le_cocompact_limit c m limit x
  have pp := no_local_max_le_cocompact_limit c.neg nm limit.neg p
  change -h p ≤ -l at pp
  exact xx.trans (neg_le_neg_iff.mp pp)

end TwoAxisHelicoid.Paper
