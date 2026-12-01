import TwoAxisHelicoid.PaperCenteredEndDisks
import TwoAxisHelicoid.MinimalDiskMultiGraph

/-!
# Actual CM II multigraphs on the unmarked paper surface

A curvature blow-up pair sufficiently far from the one fixed compact core
produces an actual embedded multivalued graph, in the direction supplied by CM.
No asymptotic direction, metric, normal, conformal chart or disk is postulated.
The two quantitative point-selection premises remain explicit: this theorem
does not assert that such pairs exist, nor that their rotations agree at
different scales. Those are subsequent steps of the geometric end problem.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Metric Topology Function
open scoped ContDiff Manifold RealInnerProductSpace

theorem paper_end_blowup_pair_multigraph {Ω ε : ℝ} {N : ℕ}
    (Ωp : 1 < Ω) (εp : 0 < ε) (Np : 0 < N) :
    ∃ C lo hi : ℝ, 1 ≤ C ∧ 0 < lo ∧ lo ≤ hi ∧ Ω*hi < 1 ∧
      ∀ s : PaperSurface, ∃ B : ℝ, 0 < B ∧
        ∀ (p : s.carrier) (r₀ : ℝ), 0 < r₀ →
          B+5*r₀ ≤ ‖coordinateToEuclidean (s.position p)‖ →
          2 * surfaceCurvatureScale s.position p ^ 2 = C ^ 2 / r₀ ^ 2 →
          (∀ q : s.carrier,
            dist (coordinateToEuclidean (s.position q)) (coordinateToEuclidean (s.position p)) ≤ r₀ →
            surfaceCurvatureScale s.position q ≤ 2 * surfaceCurvatureScale s.position p) →
          ∃ (ρ : ℝ) (T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ))
            (Ψ : ℂ → s.carrier) (u : ℂ → ℝ) (α : ℝ),
            0 < ρ ∧ ρ < r₀/Ω ∧ ρ ∈ Icc (lo*r₀) (hi*r₀) ∧
            AlmostFlatMultigraph (fun q => s.position q-s.position p)
              (surfaceCurvatureScale s.position) T Ψ u ρ (Ω*ρ) α N ε ∧
            InjOn Ψ (almostFlatLogRegion ρ (Ω*ρ) α N) := by
  obtain ⟨C,lo,hi,C1,lop,lohi,upper,graphs⟩ := minimal_ball_disk_multigraph Ωp εp Np
  refine ⟨C,lo,hi,C1,lop,lohi,upper,?_⟩
  intro s
  obtain ⟨B,Bp,disks⟩ := paper_centered_end_disks s
  refine ⟨B,Bp,?_⟩
  intro p r₀ rp far value control
  obtain ⟨R,bounds,pin,disk,_⟩ := disks r₀ rp p far
  let V := connectedComponentIn
    ((coordinateToEuclidean ∘ s.position) ⁻¹'
      ball (coordinateToEuclidean (s.position p)) R) p
  let Y := fun q => s.position q-s.position p
  have curv (q : s.carrier) : surfaceCurvatureScale Y q = surfaceCurvatureScale s.position q :=
    surfaceCurvatureScale_sub s.regular_charts s.minimal p q
  have centered : Y p = 0 := sub_self _
  have margin : 3*r₀ < 2*(R/2) := by linarith [bounds.1]
  have val : 2 * surfaceCurvatureScale Y p ^ 2 = C ^ 2 / r₀ ^ 2 := by rwa [curv]
  have ctrl (q : s.carrier) (_ : q ∈ V)
      (near : dist (coordinateToEuclidean (Y q)) 0 ≤ r₀) :
      surfaceCurvatureScale Y q ≤ 2 * surfaceCurvatureScale Y p := by
    rw [curv,curv]
    apply control q
    simpa only [Y,map_sub,dist_zero_right,dist_eq_norm,sub_zero] using near
  obtain ⟨ρ,T,Ψ,u,α,ρp,small,range,graph,injective,_⟩ :=
    graphs s.carrier Y V (R/2) 2 disk p r₀ pin centered rp margin val ctrl
  refine ⟨ρ,T,Ψ,u,α,ρp,small,range,?_,injective⟩
  refine ⟨graph.orthogonal,graph.continuous,graph.graph,graph.smooth,graph.minimal,graph.gradient,?_⟩
  intro w hw
  have bound := graph.curvature w hw
  rwa [curv] at bound

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_end_blowup_pair_multigraph
