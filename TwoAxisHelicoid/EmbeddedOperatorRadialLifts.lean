import TwoAxisHelicoid.ClosedSurfaceTangentSegments
import TwoAxisHelicoid.ImmersedTangentProjection
import Mathlib.Analysis.ODE.Gronwall

namespace TwoAxisHelicoid
open Complex Set Metric Filter Topology
open scoped Topology ContDiff NNReal

/-- Bounded smooth fields of tangent linear maps integrate into actual
surface curves. The endpoints vary continuously with the direction. This
is the radial lifting construction used to produce uniform graph patches. -/
theorem embedded_operator_radial_lifts {S : Set (Fin 3 → ℝ)} (closed : IsClosed S)
    {A : (Fin 3 → ℝ) → SurfaceEuclideanSpace →L[ℝ] (Fin 3 → ℝ)}
    (smooth : ContDiff ℝ 1 A) {C : ℝ} (Cp : 0 ≤ C) (bound : ∀ x, ‖A x‖ ≤ C)
    (charts : ∀ x ∈ S, ∃ (Y : ℂ → Fin 3 → ℝ) (z : ℂ), Y z = x ∧
      ContDiffAt ℝ 2 Y z ∧ Function.Injective (fderiv ℝ Y z) ∧
      ∀ᶠ w in 𝓝 z, Y w ∈ S ∧ ∀ u : SurfaceEuclideanSpace,
        ∃ v : ℂ, fderiv ℝ Y w v = A (Y w) u)
    {x : Fin 3 → ℝ} (inside : x ∈ S) {r : ℝ} (rp : 0 < r) :
    ∃ γ : SurfaceEuclideanSpace → ℝ → Fin 3 → ℝ,
      (∀ u, γ u 0 = x) ∧
      (∀ u t, t ∈ Ioo (-1 : ℝ) 2 → γ u t ∈ S ∧ HasDerivAt (γ u) (A (γ u t) u) t) ∧
      (∀ u t, t ∈ Icc (0 : ℝ) 1 → dist (γ u t) x ≤ C * ‖u‖ * t) ∧
      ContinuousOn (fun u => γ u 1) (ball 0 r) := by
  have existsOrbit (u : SurfaceEuclideanSpace) : ∃ g : ℝ → Fin 3 → ℝ,
      g 0 = x ∧ ∀ t ∈ Ioo (-1 : ℝ) 2, g t ∈ S ∧ HasDerivAt g (A (g t) u) t := by
    apply closed_surface_unit_time_orbit closed (smooth.clm_apply contDiff_const)
      (mul_nonneg Cp (norm_nonneg u))
      (fun y => ((A y).le_opNorm u).trans (mul_le_mul_of_nonneg_right (bound y) (norm_nonneg u)))
      ?_ inside
    intro y hy
    obtain ⟨Y,z,value,sy,iy,tangent⟩ := charts y hy
    exact ⟨Y,z,value,sy,iy,tangent.mono (fun w hw => ⟨hw.1, hw.2 u⟩)⟩
  choose γ start orbit using existsOrbit
  have ode (u : SurfaceEuclideanSpace) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      γ u t ∈ S ∧ HasDerivAt (γ u) (A (γ u t) u) t :=
    orbit u t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have travel (u : SurfaceEuclideanSpace) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      dist (γ u t) x ≤ C * ‖u‖ * t := by
    simpa only [start, ← dist_eq_norm, sub_zero] using norm_image_sub_le_of_norm_deriv_le_segment'
      (fun s hs => (ode u s hs).2.hasDerivWithinAt)
      (fun s _ => ((A (γ u s)).le_opNorm u).trans
        (mul_le_mul_of_nonneg_right (bound (γ u s)) (norm_nonneg u))) t ht
  let P := fun u t => (γ u t,u)
  let W := fun z : (Fin 3 → ℝ) × SurfaceEuclideanSpace => (A z.1 z.2,(0 : SurfaceEuclideanSpace))
  have sw : ContDiff ℝ 1 W := ((smooth.comp contDiff_fst).clm_apply contDiff_snd).prodMk contDiff_const
  let K := closedBall (x,(0 : SurfaceEuclideanSpace)) (C*r+r)
  obtain ⟨L,lip⟩ := sw.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall (x,(0 : SurfaceEuclideanSpace)) (C*r+r)) (isCompact_closedBall _ _)
  have track (u : SurfaceEuclideanSpace) (hu : u ∈ ball 0 r) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : P u t ∈ K := by
    have small : ‖u‖ < r := by simpa only [mem_ball, dist_zero_right] using hu
    change max (dist (γ u t) x) (dist u 0) ≤ C*r+r
    rw [dist_zero_right]
    apply max_le
    · calc
        _ ≤ C*‖u‖*t := travel _ _ ht
        _ ≤ C*r*1 := mul_le_mul (mul_le_mul_of_nonneg_left small.le Cp)
          ht.2 ht.1 (mul_nonneg Cp rp.le)
        _ ≤ _ := by rw [mul_one]; linarith
    · linarith [mul_nonneg Cp rp.le]
  have dd (u : SurfaceEuclideanSpace) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (P u) (W (P u t)) t := (ode u t ht).2.prodMk (hasDerivAt_const t u)
  have continuous (u : SurfaceEuclideanSpace) : ContinuousOn (P u) (Icc (0 : ℝ) 1) :=
    fun t ht => (dd u t ht).continuousAt.continuousWithinAt
  refine ⟨γ, start, orbit, travel, ?_⟩
  let k : ℝ≥0 := ⟨Real.exp L, (Real.exp_pos _).le⟩
  apply LipschitzOnWith.continuousOn (K := k)
  apply LipschitzOnWith.of_dist_le_mul
  intro u hu v hv
  have same := dist_le_of_trajectories_ODE_of_mem (v := fun _ => W) (s := fun _ => K)
    (fun _ _ => lip) (continuous u)
    (fun t ht => (dd u t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => track u hu t (Ico_subset_Icc_self ht)) (continuous v)
    (fun t ht => (dd v t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => track v hv t (Ico_subset_Icc_self ht))
    (δ := dist u v) (by simp [P, Prod.dist_eq, start]) 1 (right_mem_Icc.mpr zero_le_one)
  have first : dist (γ u 1) (γ v 1) ≤ dist (P u 1) (P v 1) := le_max_left _ _
  change dist (γ u 1) (γ v 1) ≤ Real.exp (L : ℝ) * dist u v
  exact first.trans (by simpa only [sub_zero, mul_one, mul_comm (dist u v)] using same)

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.embedded_operator_radial_lifts
