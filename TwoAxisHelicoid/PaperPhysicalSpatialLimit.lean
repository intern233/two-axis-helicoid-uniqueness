import TwoAxisHelicoid.ReferencePlaneMinimalGraph
import TwoAxisHelicoid.PaperHeightLevelDomains

noncomputable section
namespace TwoAxisHelicoid.Paper
open Filter Set Topology Complex
open scoped Topology RealInnerProductSpace

private theorem upper_bound_at_single_end {X : Type*} [TopologicalSpace X]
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

/-- Every nonzero Euclidean projection of a raw, one-ended genus-one paper
surface fails to have a finite limit at the end. -/
theorem PaperSurface.no_finite_nonzero_projection (s : PaperSurface)
    (V : SurfaceEuclideanSpace) (vn : V≠0) (l : ℝ) :
    ¬ Tendsto (fun p : s.carrier => ⟪V,coordinateToEuclidean (s.position p)⟫)
      (cocompact s.carrier) (𝓝 l) := by
  have frame (v : SurfaceEuclideanSpace) (unit : ‖v‖=1) : ∃ F : HelicoidSpatialFrame,
      ∀ x : Fin 3 → ℝ, F.homeo x 2=⟪v,coordinateToEuclidean x⟫ := by
    let F : HelicoidSpatialFrame := ⟨referencePlaneFrameMap unit,referencePlaneFrameMap_orthogonal unit,0⟩
    refine ⟨F,fun x => ?_⟩
    change (0+referencePlaneFrameMap unit x : Fin 3 → ℝ) 2=_
    rw [zero_add,referencePlaneFrameMap_apply]
    rfl
  let U := ‖V‖⁻¹ • V
  have n : ‖V‖≠0 := norm_ne_zero_iff.mpr vn
  have un : ‖U‖=1 := by rw [show U=_ from rfl,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg V)),inv_mul_cancel₀ n]
  let f := fun p : s.carrier => ⟪U,coordinateToEuclidean (s.position p)⟫
  have no (x : SurfaceEuclideanSpace) (ux : ‖x‖=1) (p : s.carrier) :
      ¬ IsLocalMax (fun q : s.carrier => ⟪x,coordinateToEuclidean (s.position q)⟫) p := by
    obtain ⟨F,eq⟩ := frame x ux
    simpa only [eq] using s.frame_height_no_local_max F p
  have m : ∀ p, ¬ IsLocalMax f p := no U un
  have mn : ∀ p, ¬ IsLocalMax (fun q => -f q) p := by
    intro p
    simpa only [f,inner_neg_left] using no (-U) (by simpa only [norm_neg] using un) p
  have cf : Continuous f := continuous_const.inner (coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous)
  intro t
  have lim : Tendsto f (cocompact s.carrier) (𝓝 (‖V‖⁻¹*l)) := by
    simpa only [f,U,real_inner_smul_left] using (t.const_mul ‖V‖⁻¹)
  let _ := punctured_torus_is_path_connected s.modelTorus
  obtain ⟨q⟩ := (inferInstance : Nonempty (PuncturedPeriodTorus s.modelTorus))
  let p := s.topologicalType.symm q
  apply m p
  apply Filter.Eventually.of_forall
  intro x
  have upper := upper_bound_at_single_end cf m lim x
  have lower := upper_bound_at_single_end cf.neg mn lim.neg p
  exact upper.trans (neg_le_neg_iff.mp lower)

end TwoAxisHelicoid.Paper
