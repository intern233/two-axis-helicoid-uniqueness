import TwoAxisHelicoid.PaperUniformEndDisks
import TwoAxisHelicoid.RegularExtrinsicSphereCenters

namespace TwoAxisHelicoid.Paper
open Set Metric Filter Topology
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- Regular cutting spheres for a paper surface are dense among all centers,
at every positive radius, without any end hypothesis. -/
theorem paper_dense_regular_sphere_centers (s : PaperSurface)
    (R : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) {r : ℝ} (rp : 0 < r) :
    let Y := R ∘ s.position
    let X := coordinateToEuclidean ∘ Y
    Dense {c : SurfaceEuclideanSpace | ∀ q : s.carrier, dist (X q) c=r →
      ∃ a : s.carrier, q∈(chartAt ℂ a).source ∧ ∃ v : ℂ,
        ⟪coordinateToEuclidean (fderiv ℝ (Y ∘ (chartAt ℂ a).symm) ((chartAt ℂ a) q) v),c-X q⟫≠0} := by
  intro Y X
  let _ : SecondCountableTopology s.carrier := s.closedEmbedding.isEmbedding.secondCountableTopology
  have reg (p : s.carrier) : RegularImmersionChart Y (chartAt ℂ p) := by
    intro z hz
    obtain ⟨smooth,inj⟩ := smooth_surface_regular_manifold_chart s.smooth s.immersion p z hz
    have d := (R.toContinuousLinearMap.hasFDerivAt.comp z (smooth.differentiableAt (by simp)).hasFDerivAt).fderiv
    refine ⟨R.contDiff.contDiffAt.comp z smooth,?_⟩
    change Function.Injective (fderiv ℝ (R.toContinuousLinearMap ∘ (s.position ∘ (chartAt ℂ p).symm)) z)
    rw [d]
    exact R.injective.comp inj
  exact dense_regular_extrinsic_sphere_centers Y (chartAt ℂ) (mem_chart_source ℂ) reg rp

/-- Outside one fixed compact core, disks can be cut at any scale up to the
distance from the core. A small displacement of the center makes the sphere
regular. The same disk contains the centered half-radius component and lies
in the centered doubled ball. No curvature, axes, or asymptotic premise occurs. -/
theorem paper_regular_disks_at_all_exterior_scales (s : PaperSurface)
    (R : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) :
    let X := coordinateToEuclidean ∘ R ∘ s.position
    ∃ B : ℝ, 0 < B ∧ ∀ r : ℝ, 0 < r → ∀ p : s.carrier, B+2*r≤‖X p‖ →
      ∃ c : SurfaceEuclideanSpace, dist (X p) c<r/4 ∧
        let V := connectedComponentIn (X ⁻¹' ball c r) p
        p∈V ∧ connectedComponentIn (X ⁻¹' ball (X p) (r/2)) p ⊆ V ∧
        V ⊆ X ⁻¹' ball (X p) (2*r) ∧
        (∀ q∈frontier V, X q∈sphere c r) ∧
        ∃ D : closedBall (0:ℂ) 1 ≃ₜ closure V, ∀ z, z.1∈ball (0:ℂ) 1 ↔ (D z).1∈V := by
  intro X
  obtain ⟨B,Bp,cuts⟩ := paper_transverse_ball_closed_disks_outside_fixed_core s R
  refine ⟨B,Bp,?_⟩
  intro r rp p far
  have dense := paper_dense_regular_sphere_centers s R rp
  obtain ⟨c,trans,near⟩ := dense.exists_mem_open (isOpen_ball (x := X p) (ε := r/4))
    ⟨X p,mem_ball_self (by positivity)⟩
  have close : dist (X p) c<r/4 := (dist_comm _ _).trans_lt (mem_ball.mp near)
  have center_far : B+r≤‖c‖ := by
    have n := norm_sub_norm_le (X p) c
    rw [← dist_eq_norm] at n
    linarith
  have inside : X p∈ball c r := by
    change dist (X p) c<r
    linarith
  have sub : X ⁻¹' ball (X p) (r/2) ⊆ X ⁻¹' ball c r := by
    intro q h
    change dist (X q) c<r
    have hq : dist (X q) (X p)<r/2 := h
    linarith [dist_triangle (X q) (X p) c]
  have large : X ⁻¹' ball c r ⊆ X ⁻¹' ball (X p) (2*r) := by
    intro q h
    change dist (X q) (X p)<2*r
    have hq : dist (X q) c<r := h
    linarith [dist_triangle (X q) c (X p),dist_comm c (X p)]
  obtain ⟨boundary,D,interior⟩ := cuts r rp c center_far trans p inside
  exact ⟨c,close,mem_connectedComponentIn inside,connectedComponentIn_mono p sub,
    (connectedComponentIn_subset _ _).trans large,boundary,D,interior⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_dense_regular_sphere_centers
#print axioms TwoAxisHelicoid.Paper.paper_regular_disks_at_all_exterior_scales
