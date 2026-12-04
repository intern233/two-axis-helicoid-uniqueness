import TwoAxisHelicoid.PaperBoundaryTangentComposition
import TwoAxisHelicoid.PaperCenteredPlaqueSmoothGap
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Manifold Bundle
open scoped Topology ContDiff Manifold NNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- Every interior sequence approaching the boundary of the actual touching
disk approaches the same missing endpoint. Control of all unit tangent vectors
there forces the derivative of the signed height gap to vanish along it. -/
theorem missing_disk_gap_gradient_vanishes
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    [T2Space M] [PreconnectedSpace M] (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    (P : M → E3) (sm : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) ∞ P)
    (G : E3 → ℝ) (o : E3) (sg : ContDiffAt ℝ 2 G o)
    (H : ℂ → M) (c y : ℂ) {r : ℝ} (pr : 0 < r) (edge : y ∈ sphere c r)
    (sh : ∀ z∈ball c r,ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ H z) {C : ℝ≥0} :
    letI := intrinsicSurfaceMetric g
    let u:=H ∘ diskRadialApproach c y
    LipschitzWith 1 P → LipschitzOnWith C H (ball c r) → CauchySeq u →
    (¬ ∃ x,Tendsto u atTop (𝓝 x)) → Tendsto (P ∘ u) atTop (𝓝 o) →
    (∀ w : ℕ → M, CauchySeq w → (¬∃ x,Tendsto w atTop (𝓝 x)) → Tendsto (P ∘ w) atTop (𝓝 o) →
      ∀ ε : ℝ,0<ε → ∀ᶠ n in atTop,∀ v:TangentSpace 𝓘(ℝ,ℂ) (w n),
        let t:=mvfderiv 𝓘(ℝ,ℂ) P (w n) v
        ‖t‖=1 → |fderiv ℝ G o t|<ε) →
    ∀ z : ℕ → ℂ, (∀ n,z n ∈ball c r) → Tendsto z atTop (𝓝 y) →
      Tendsto (fun n=>‖fderiv ℝ (G ∘ P ∘ H) (z n)‖) atTop (𝓝 0) := by
  let _:=intrinsicSurfaceMetric g
  intro u lp lh cu missing cv tangent z inside zz
  let w := H ∘ z
  have close : Tendsto (fun n=>dist (u n) (w n)) atTop (𝓝 0) := by
    have near := (diskRadialApproach_tendsto c y).dist zz
    apply squeeze_zero (fun _=>dist_nonneg) (fun n=>lh.dist_le_mul _ (diskRadialApproach_mem pr (sphere_subset_closedBall edge) n) _ (inside n))
    simpa only [dist_self,mul_zero] using (tendsto_const_nhds (x:=(C:ℝ))).mul near
  have mw : ¬∃ q,Tendsto w atTop (𝓝 q) := by
    rintro ⟨q,tq⟩
    exact missing ⟨q,tq.congr_dist (by simpa only [dist_comm] using close)⟩
  have space : Tendsto (P ∘ w) atTop (𝓝 o) := by
    apply cv.congr_dist
    exact squeeze_zero (fun _=>dist_nonneg) (fun n=>by simpa using lp.dist_le_mul (u n) (w n)) close
  have actual := tangent w (cauchy_of_asymptotic_distance cu close) mw space
  let J := P ∘ H
  have dj (v:ℂ) (hv:v∈ball c r) : DifferentiableAt ℝ J v :=
    ((contMDiffAt_iff_contDiffAt.mp ((sm (H v)).comp v (sh v hv))).differentiableAt (by simp))
  apply disk_gap_derivative_tends_to_zero isOpen_ball J G inside space sg dj (lp.comp_lipschitzOnWith lh)
  intro ε ep
  filter_upwards [actual ε ep] with n ctl
  rintro t ⟨v,eq⟩ unit
  have chain := mvfderiv_comp_apply (z n) ((sm _).mdifferentiableAt (by simp)) ((sh _ (inside n)).mdifferentiableAt (by simp))
    (v : TangentSpace 𝓘(ℝ,ℂ) (z n))
  have val : mvfderiv 𝓘(ℝ,ℂ) P (w n) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) H (z n) v) = t := by
    apply chain.symm.trans
    rw [mvfderiv_eq_fderiv]
    exact eq
  rw [← val] at unit ⊢
  exact ctl _ unit
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.missing_disk_gap_gradient_vanishes
