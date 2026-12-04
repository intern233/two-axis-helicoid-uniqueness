import TwoAxisHelicoid.PaperMissingEndObstructsFullProjectionDisk
import TwoAxisHelicoid.PaperInverseProjectionDiskMetric
import TwoAxisHelicoid.PaperMissingEndUniqueSpatialTube
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Bundle Manifold Metric
open scoped Topology ContDiff Manifold ENNReal NNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- The missing endpoint of an actual inverse disk lies over exactly the
known missing spatial value. The lift stays strictly inside the prescribed
tube, so loss of a point of its boundary cannot explain the obstruction. -/
theorem physical_missing_end_has_touching_projection_disk
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    [T2Space M] [PreconnectedSpace M] (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    (P : M → E3) (proj : E3 → ℂ) (cproj : Continuous proj) (u : ℕ → M) (b : E3) (K C : ℝ≥0)
    {d R : ℝ} (dp : 0 < d) (rp : 0 < R) (margin : (C:ℝ)*R < d) :
    letI := intrinsicSurfaceMetric g
    let F := proj ∘ P
    LipschitzWith K F → (∀ p : M, ∀ r : ℝ, 0 < r → IsPreconnected (ball p r)) →
    CauchySeq u → (¬ ∃ q, Tendsto u atTop (𝓝 q)) →
    (∀ᶠ j in atTop, ∀ q ∈ ball (u j) d, IsLocalDiffeomorphAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F q ∧
      ∀ v : TangentSpace 𝓘(ℝ,ℂ) q, Real.sqrt (g.inner q v v) ≤ (C:ℝ)*‖mvfderiv 𝓘(ℝ,ℂ) F q v‖) →
    (∀ᶠ j in atTop, ∀ w : ℕ → M, (∀ n, w n ∈ closedBall (u j) d) → CauchySeq w →
      (¬ ∃ q, Tendsto w atTop (𝓝 q)) → Tendsto (P ∘ w) atTop (𝓝 b)) →
    ∀ᶠ j in atTop, ∃ r : ℝ, 0 < r ∧ r < R ∧ proj b ∈ sphere (F (u j)) r ∧
      ∃ H : ℂ → M, H (F (u j)) = u j ∧ LipschitzOnWith C H (ball (F (u j)) r) ∧
        (∀ z ∈ ball (F (u j)) r, F (H z) = z ∧ H z ∈ ball (u j) d ∧
          ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ H z) ∧
        let w := H ∘ diskRadialApproach (F (u j)) (proj b)
        CauchySeq w ∧ (¬ ∃ q, Tendsto w atTop (𝓝 q)) ∧ Tendsto (P ∘ w) atTop (𝓝 b) := by
  let _ := intrinsicSurfaceMetric g
  intro F lip pc cu missing localF uniqueLimit
  have hloc : ∀ᶠ j in atTop, IsLocalHomeomorphOn F (ball (u j) d) := by
    filter_upwards [localF] with j hj
    exact (show IsLocalDiffeomorphOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F (ball (u j) d) from fun q => (hj q q.2).1).isLocalHomeomorphOn
  have obstruction := missing_cauchy_tail_obstructs_full_inverse_disk F lip pc cu missing dp rp hloc
  filter_upwards [localF,uniqueLimit,obstruction,hloc] with j bound unique fail hlocal
  let U := ball (u j) d
  let p : U := ⟨u j,mem_ball_self dp⟩
  let f := U.domRestrict F
  have localU : IsLocalHomeomorph f := by
    apply isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr
    exact hlocal.comp isOpen_ball.isOpenEmbedding_subtypeVal.isLocalHomeomorph.isLocalHomeomorphOn
      (fun x _ => x.2)
  have ctl (r : ℝ) (L : PointedProjectionDisk f p r) := pointed_projection_disk_intrinsic_lipschitz g F U C bound p r L
  obtain ⟨r,pr,rR,L,z,edge,cr,miss,project⟩ := maximal_projection_has_missing_radial_end localU p fail ctl
  let H (v : ℂ) : M := (L.lift v).val
  let w := H ∘ diskRadialApproach (F (u j)) z
  have cw : CauchySeq w := uniformContinuous_subtype_val.comp_cauchySeq cr
  have small (n : ℕ) : w n ∈ closedBall (u j) ((C:ℝ)*R) := by
    have nz := diskRadialApproach_mem pr (sphere_subset_closedBall edge) n
    have h := (ctl r L).dist_le_mul _ nz _ (mem_ball_self pr)
    change dist (L.lift (diskRadialApproach (f p) z n)) (L.lift (f p)) ≤ (C:ℝ)*dist (diskRadialApproach (f p) z n) (f p) at h
    rw [L.center] at h
    exact h.trans (mul_le_mul_of_nonneg_left ((show dist _ _ < r from nz).le.trans rR.le) C.2)
  have mw : ¬ ∃ q, Tendsto w atTop (𝓝 q) := by
    rintro ⟨q,cq⟩
    have qd : q ∈ closedBall (u j) ((C:ℝ)*R) := isClosed_closedBall.mem_of_tendsto cq (Eventually.of_forall small)
    exact miss ⟨⟨q,(closedBall_subset_ball margin) qd⟩,tendsto_subtype_rng.mpr cq⟩
  have limit := unique w (fun n => closedBall_subset_closedBall margin.le (small n)) cw mw
  have eq : proj b = z := tendsto_nhds_unique ((cproj.tendsto b).comp limit) project
  subst z
  refine ⟨r,pr,rR,edge,H,congrArg Subtype.val L.center,ctl r L,?_,cw,mw,limit⟩
  intro v hv
  refine ⟨L.right_inv v hv,(L.lift v).property,?_⟩
  exact (continuous_right_inverse_of_local_projection F H (bound _ (L.lift v).property).1
    (continuous_subtype_val.continuousAt.comp (L.continuousOn.continuousAt (isOpen_ball.mem_nhds hv)))
    (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hv) L.right_inv)).1
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.physical_missing_end_has_touching_projection_disk
