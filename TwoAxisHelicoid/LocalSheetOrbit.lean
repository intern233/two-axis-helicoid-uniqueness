import TwoAxisHelicoid.ClosedSurfaceTangentSegments
import TwoAxisHelicoid.EmbeddedOperatorRadialLifts
import TwoAxisHelicoid.EmbeddedNormalPlaneLift

/-!
# Local sheet constructor, part 1: orbits on a properly embedded piece

The repository constructs the curvature-scale sheets (`minimal_curvature_ball_uniform_tangent_graph`)
for a *closed* embedded surface: the radial lifts of the inverse-projection field are integral
curves of an ambient field tangent to the surface, and closedness of the surface makes the set of
times spent on the surface closed. For an embedded minimal disk in a ball only a compact piece
`Y(M) ∩ B̄_{ρ₀}(Y p)` is closed. The orbits that are used have speed `≤ B` on the time interval
`(-1, 2)`, so they stay in `B_{2B}(Y p)`; when `2B < ρ₀` closedness of the piece suffices.

Copy-with-modification (requested by the coordinator) of
* `closed_surface_unit_time_orbit` → `local_surface_unit_time_orbit`,
* `embedded_operator_radial_lifts` → `local_operator_radial_lifts`,
* `embedded_surface_field_extension` → `local_surface_field_extension`,
* `embedded_normal_plane_lift_extension` → `local_normal_plane_lift_extension`,
with the global closedness replaced by closedness of the piece and the conclusions restricted to
the piece (or to `u ∈ B_r`).
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Metric Filter Topology
open scoped Topology ContDiff NNReal RealInnerProductSpace

/-- The Cartesian coordinate map `ℓ²₃ → ℓ^∞₃` has norm at most one. -/
theorem surfaceCartesian_opNorm_le_one :
    ‖surfaceCartesianEquiv.toContinuousLinearMap‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun i => ?_
  change ‖x i‖ ≤ ‖x‖
  rw [EuclideanSpace.norm_eq x, Real.norm_eq_abs]
  apply Real.abs_le_sqrt
  have hs := Finset.single_le_sum (f := fun j => ‖x j‖ ^ 2) (fun j _ => sq_nonneg _)
    (Finset.mem_univ i)
  rw [Real.norm_eq_abs, sq_abs] at hs
  exact hs

/-- **A bounded ambient field tangent to a properly embedded piece has unit-time orbits on the
surface.** -/
theorem local_surface_unit_time_orbit {S : Set (Fin 3 → ℝ)} {x : Fin 3 → ℝ} {ρ₀ : ℝ}
    (hS : IsClosed (S ∩ closedBall x ρ₀))
    {V : (Fin 3 → ℝ) → (Fin 3 → ℝ)} (hV : ContDiff ℝ 1 V) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ y, ‖V y‖ ≤ B) (reach : 2 * B < ρ₀)
    (chart : ∀ y ∈ S ∩ ball x ρ₀, ∃ (X : ℂ → Fin 3 → ℝ) (z : ℂ), X z = y ∧
      ContDiffAt ℝ 2 X z ∧ Function.Injective (fderiv ℝ X z) ∧
      ∀ᶠ w in 𝓝 z, X w ∈ S ∧ ∃ v, fderiv ℝ X w v = V (X w))
    (hx : x ∈ S) :
    ∃ γ : ℝ → Fin 3 → ℝ, γ 0 = x ∧ ∀ t ∈ Ioo (-1:ℝ) 2,
      γ t ∈ S ∧ dist (γ t) x < ρ₀ ∧ HasDerivAt γ (V (γ t)) t := by
  let a : ℝ≥0 := ⟨2*(B+1),by positivity⟩
  let b : ℝ≥0 := ⟨B,hB⟩
  obtain ⟨K,hK⟩ := hV.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall x (a:ℝ)) (isCompact_closedBall x (a:ℝ))
  have hp : IsPicardLindelof (fun _ : ℝ => V) (tmin := -1) (tmax := 2)
      ⟨0,by norm_num⟩ x a 0 b K := by
    apply IsPicardLindelof.of_time_independent (fun y _ => hb y) hK
    change B*max ((2:ℝ)-0) (0-(-1)) ≤ 2*(B+1)-0
    norm_num
    linarith
  obtain ⟨γ,h0,hwithin⟩ := hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  let J := Ioo (-1:ℝ) 2
  have der (t) (ht : t ∈ J) : HasDerivAt γ (V (γ t)) t :=
    (hwithin t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  -- the orbit stays well inside the ball
  have stays (t) (ht : t ∈ J) : dist (γ t) x < ρ₀ := by
    have hmv := (convex_Ioo (-1:ℝ) 2).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := γ) (f' := fun s => V (γ s)) (fun s hs => (der s hs).hasDerivWithinAt)
      (fun s _ => hb (γ s)) (show (0:ℝ) ∈ J by norm_num [J]) ht
    rw [h0, ← dist_eq_norm, Real.norm_eq_abs] at hmv
    have habs : |t - 0| < 2 := by
      rw [sub_zero, abs_lt]
      exact ⟨by linarith [ht.1], ht.2⟩
    calc dist (γ t) x ≤ B * |t - 0| := hmv
      _ ≤ B * 2 := mul_le_mul_of_nonneg_left habs.le hB
      _ < ρ₀ := by linarith
  let P := {t : J | γ t.1 ∈ S}
  have ct : Continuous (fun t : J => γ t.1) :=
    continuous_iff_continuousAt.mpr fun t =>
      (der _ t.2).continuousAt.comp continuous_subtype_val.continuousAt
  have hP : P = (fun t : J => γ t.1) ⁻¹' (S ∩ closedBall x ρ₀) := by
    ext t
    constructor
    · intro h
      exact ⟨h, (stays t.1 t.2).le⟩
    · intro h
      exact h.1
  have closed : IsClosed P := by
    rw [hP]
    exact hS.preimage ct
  have op : IsOpen P := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    obtain ⟨X,z,hz,hs,hi,htan⟩ := chart (γ t.1) ⟨ht, stays t.1 t.2⟩
    have hd : ∀ᶠ s in 𝓝 t.1, HasDerivAt γ (V (γ s)) s := by
      filter_upwards [isOpen_Ioo.mem_nhds t.2] with s h
      exact der s h
    exact continuous_subtype_val.continuousAt.eventually
      (smooth_tangent_orbit_local hs hi (hV.contDiffAt) htan hd hz.symm)
  let : PreconnectedSpace J := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  have hmem : (⟨0,by norm_num [J]⟩ : J) ∈ P := by
    change γ 0 ∈ S
    rwa [h0]
  have hall : P = univ := IsClopen.eq_univ ⟨closed,op⟩ ⟨_,hmem⟩
  refine ⟨γ,h0,?_⟩
  intro t ht
  exact ⟨(show (⟨t,ht⟩ : J) ∈ P by rw [hall]; exact mem_univ _), stays t ht, der t ht⟩

/-- **Radial lifts on a properly embedded piece.** -/
theorem local_operator_radial_lifts {S : Set (Fin 3 → ℝ)} {x : Fin 3 → ℝ} {ρ₀ : ℝ}
    (closed : IsClosed (S ∩ closedBall x ρ₀))
    {A : (Fin 3 → ℝ) → SurfaceEuclideanSpace →L[ℝ] (Fin 3 → ℝ)}
    (smooth : ContDiff ℝ 1 A) {C : ℝ} (Cp : 0 ≤ C) (bound : ∀ x, ‖A x‖ ≤ C)
    (charts : ∀ y ∈ S ∩ ball x ρ₀, ∃ (Y : ℂ → Fin 3 → ℝ) (z : ℂ), Y z = y ∧
      ContDiffAt ℝ 2 Y z ∧ Function.Injective (fderiv ℝ Y z) ∧
      ∀ᶠ w in 𝓝 z, Y w ∈ S ∧ ∀ u : SurfaceEuclideanSpace,
        ∃ v : ℂ, fderiv ℝ Y w v = A (Y w) u)
    (inside : x ∈ S) {r : ℝ} (rp : 0 < r) (reach : 2 * C * r < ρ₀) :
    ∃ γ : SurfaceEuclideanSpace → ℝ → Fin 3 → ℝ,
      (∀ u, γ u 0 = x) ∧
      (∀ u ∈ ball (0 : SurfaceEuclideanSpace) r, ∀ t, t ∈ Ioo (-1 : ℝ) 2 →
        γ u t ∈ S ∧ dist (γ u t) x < ρ₀ ∧ HasDerivAt (γ u) (A (γ u t) u) t) ∧
      (∀ u ∈ ball (0 : SurfaceEuclideanSpace) r, ∀ t, t ∈ Icc (0 : ℝ) 1 →
        dist (γ u t) x ≤ C * ‖u‖ * t) ∧
      ContinuousOn (fun u => γ u 1) (ball 0 r) := by
  have existsOrbit (u : SurfaceEuclideanSpace) : ∃ g : ℝ → Fin 3 → ℝ, g 0 = x ∧
      (u ∈ ball (0 : SurfaceEuclideanSpace) r →
        ∀ t ∈ Ioo (-1 : ℝ) 2, g t ∈ S ∧ dist (g t) x < ρ₀ ∧ HasDerivAt g (A (g t) u) t) := by
    by_cases hu : u ∈ ball (0 : SurfaceEuclideanSpace) r
    · have small : ‖u‖ < r := by simpa only [mem_ball, dist_zero_right] using hu
      have reachU : 2 * (C * ‖u‖) < ρ₀ := by
        have : C * ‖u‖ ≤ C * r := mul_le_mul_of_nonneg_left small.le Cp
        linarith
      obtain ⟨g, g0, hg⟩ := local_surface_unit_time_orbit closed
        (smooth.clm_apply contDiff_const) (mul_nonneg Cp (norm_nonneg u))
        (fun y => ((A y).le_opNorm u).trans (mul_le_mul_of_nonneg_right (bound y) (norm_nonneg u)))
        reachU (by
          intro y hy
          obtain ⟨Y,z,value,sy,iy,tangent⟩ := charts y hy
          exact ⟨Y,z,value,sy,iy,tangent.mono (fun w hw => ⟨hw.1, hw.2 u⟩)⟩) inside
      exact ⟨g, g0, fun _ => hg⟩
    · exact ⟨fun _ => x, rfl, fun h => absurd h hu⟩
  choose γ start orbit using existsOrbit
  have ode (u : SurfaceEuclideanSpace) (hu : u ∈ ball (0 : SurfaceEuclideanSpace) r) (t : ℝ)
      (ht : t ∈ Icc (0 : ℝ) 1) : γ u t ∈ S ∧ HasDerivAt (γ u) (A (γ u t) u) t :=
    ⟨(orbit u hu t ⟨by linarith [ht.1], by linarith [ht.2]⟩).1,
      (orbit u hu t ⟨by linarith [ht.1], by linarith [ht.2]⟩).2.2⟩
  have travel (u : SurfaceEuclideanSpace) (hu : u ∈ ball (0 : SurfaceEuclideanSpace) r)
      (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : dist (γ u t) x ≤ C * ‖u‖ * t := by
    simpa only [start, ← dist_eq_norm, sub_zero] using norm_image_sub_le_of_norm_deriv_le_segment'
      (fun s hs => (ode u hu s hs).2.hasDerivWithinAt)
      (fun s _ => ((A (γ u s)).le_opNorm u).trans
        (mul_le_mul_of_nonneg_right (bound (γ u s)) (norm_nonneg u))) t ht
  let P := fun u t => (γ u t,u)
  let W := fun z : (Fin 3 → ℝ) × SurfaceEuclideanSpace => (A z.1 z.2,(0 : SurfaceEuclideanSpace))
  have sw : ContDiff ℝ 1 W :=
    ((smooth.comp contDiff_fst).clm_apply contDiff_snd).prodMk contDiff_const
  let K := closedBall (x,(0 : SurfaceEuclideanSpace)) (C*r+r)
  obtain ⟨L,lip⟩ := sw.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall (x,(0 : SurfaceEuclideanSpace)) (C*r+r)) (isCompact_closedBall _ _)
  have track (u : SurfaceEuclideanSpace) (hu : u ∈ ball 0 r) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      P u t ∈ K := by
    have small : ‖u‖ < r := by simpa only [mem_ball, dist_zero_right] using hu
    change max (dist (γ u t) x) (dist u 0) ≤ C*r+r
    rw [dist_zero_right]
    apply max_le
    · calc
        _ ≤ C*‖u‖*t := travel _ hu _ ht
        _ ≤ C*r*1 := mul_le_mul (mul_le_mul_of_nonneg_left small.le Cp)
          ht.2 ht.1 (mul_nonneg Cp rp.le)
        _ ≤ _ := by rw [mul_one]; linarith
    · linarith [mul_nonneg Cp rp.le]
  have dd (u : SurfaceEuclideanSpace) (hu : u ∈ ball 0 r) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (P u) (W (P u t)) t := (ode u hu t ht).2.prodMk (hasDerivAt_const t u)
  have continuous (u : SurfaceEuclideanSpace) (hu : u ∈ ball 0 r) :
      ContinuousOn (P u) (Icc (0 : ℝ) 1) :=
    fun t ht => (dd u hu t ht).continuousAt.continuousWithinAt
  refine ⟨γ, start, orbit, travel, ?_⟩
  let k : ℝ≥0 := ⟨Real.exp L, (Real.exp_pos _).le⟩
  apply LipschitzOnWith.continuousOn (K := k)
  apply LipschitzOnWith.of_dist_le_mul
  intro u hu v hv
  have same := dist_le_of_trajectories_ODE_of_mem (v := fun _ => W) (s := fun _ => K)
    (fun _ _ => lip) (continuous u hu)
    (fun t ht => (dd u hu t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => track u hu t (Ico_subset_Icc_self ht)) (continuous v hv)
    (fun t ht => (dd v hv t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => track v hv t (Ico_subset_Icc_self ht))
    (δ := dist u v) (by simp [P, Prod.dist_eq, start]) 1 (right_mem_Icc.mpr zero_le_one)
  have first : dist (γ u 1) (γ v 1) ≤ dist (P u 1) (P v 1) := le_max_left _ _
  change dist (γ u 1) (γ v 1) ≤ Real.exp (L : ℝ) * dist u v
  exact first.trans (by simpa only [sub_zero, mul_one, mul_comm (dist u v)] using same)

/-- **A bounded smooth field on a properly embedded piece has a bounded ambient extension.** -/
theorem local_surface_field_extension {M F : Type*} [TopologicalSpace M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (X : M → Fin 3 → ℝ) (he : IsEmbedding X)
    {K : Set (Fin 3 → ℝ)} (closedK : IsClosed (range X ∩ K))
    {C : Set F} (hC : Convex ℝ C) (hzero : (0:F) ∈ C) (v : (Fin 3 → ℝ) → F)
    (hb : ∀ q, v (X q) ∈ C)
    (localChart : ∀ q : M, ∃ e : OpenPartialHomeomorph M ℂ, q ∈ e.source ∧
      ContDiffAt ℝ 2 (X ∘ e.symm) (e q) ∧ Function.Injective (fderiv ℝ (X ∘ e.symm) (e q)) ∧
      ContDiffAt ℝ 1 (v ∘ X ∘ e.symm) (e q)) :
    ∃ V : (Fin 3 → ℝ) → F, ContDiff ℝ 1 V ∧ (∀ x, V x ∈ C) ∧
      ∀ q, X q ∈ K → V (X q) = v (X q) := by
  obtain ⟨V,hV,hall,heq⟩ := bounded_surface_field_extension closedK hC hzero v (by
    rintro _ ⟨⟨q,rfl⟩, -⟩
    obtain ⟨e,hq,hs,hi,hv⟩ := localChart q
    obtain ⟨τ,hτ,hleft⟩ := regular_smooth_surface_local_inverse hs hi
    have eq : (X ∘ e.symm) (e q) = X q := congrArg X (e.left_inv hq)
    have hτx : ContDiffAt ℝ 2 τ (X q) := eq ▸ hτ
    have hτq : τ (X q) = e q := eq ▸ hleft.self_of_nhds
    let g := (v ∘ X ∘ e.symm) ∘ τ
    have hg : ContDiffAt ℝ 1 g (X q) := (hτq.symm ▸ hv).comp _ (hτx.of_le (by norm_num))
    have same : ∀ᶠ y in 𝓝[range X] (X q), g y = v y := by
      rw [← he.map_nhds_eq q]
      change ∀ᶠ r in 𝓝 q, g (X r) = v (X r)
      filter_upwards [e.open_source.mem_nhds hq,(e.continuousAt hq).eventually hleft] with r hr hl
      have hv' : (X ∘ e.symm) (e r) = X r := congrArg X (e.left_inv hr)
      have hτr : τ (X r) = e r := hv' ▸ hl
      change v (X (e.symm (τ (X r)))) = v (X r)
      rw [hτr,e.left_inv hr]
    rw [eventually_nhdsWithin_iff] at same
    obtain ⟨U,hu,hsmooth⟩ := hg.contDiffOn le_rfl (by simp)
    refine ⟨U ∩ {y | y ∈ range X → g y = v y},inter_mem hu same,g,hsmooth.mono inter_subset_left,?_⟩
    intro y hy
    exact ⟨hb _, fun hyS => hy.2 hyS.1⟩)
  exact ⟨V, hV, hall, fun q hq => heq ⟨mem_range_self q, hq⟩⟩

/-- **The inverse-projection operator on a properly embedded piece extends to a bounded ambient
smooth field.** -/
theorem local_normal_plane_lift_extension {M : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ} (embedded : IsEmbedding Y)
    {K : Set (Fin 3 → ℝ)} (closedK : IsClosed (range Y ∩ K))
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {N : M → SurfaceEuclideanSpace} (continuous : Continuous N) (unit : ∀ q, ‖N q‖ = 1)
    (perpendicular : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    {n₀ : SurfaceEuclideanSpace} (reference : ‖n₀‖ = 1) :
    ∃ A : (Fin 3 → ℝ) → SurfaceEuclideanSpace →L[ℝ] (Fin 3 → ℝ),
      ContDiff ℝ 1 A ∧ (∀ x, ‖A x‖ ≤ 4 * ‖surfaceCartesianEquiv.toContinuousLinearMap‖) ∧
      ∀ q, Y q ∈ K →
        A (Y q) = surfaceCartesianEquiv.toContinuousLinearMap.comp (normalPlaneLift n₀ (N q)) := by
  classical
  let F := fun q => surfaceCartesianEquiv.toContinuousLinearMap.comp (normalPlaneLift n₀ (N q))
  let v := Function.extend Y F (fun _ => 0)
  have same (q : M) : v (Y q) = F q := embedded.injective.extend_apply _ _ q
  let C := 4 * ‖surfaceCartesianEquiv.toContinuousLinearMap‖
  have positive : 0 ≤ C := by positivity
  have bounded (q : M) : v (Y q) ∈ closedBall 0 C := by
    rw [mem_closedBall_zero_iff, same]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul_of_nonneg_left (normalPlaneLift_norm_le reference (unit q))
        (norm_nonneg surfaceCartesianEquiv.toContinuousLinearMap)).trans_eq (mul_comm _ 4))
  obtain ⟨A, smooth, bound, agrees⟩ := local_surface_field_extension Y embedded closedK
    (convex_closedBall 0 C) (mem_closedBall_self positive) v bounded (by
      intro q
      let e := chartAt ℂ q
      have inside : e q ∈ e.target := e.map_source (mem_chart_source ℂ q)
      have normal := (continuous_minimal_normal_derivative_length regular minimal continuous unit
        perpendicular q).1
      have lift : ContDiffAt ℝ 1 (fun z => normalPlaneLift n₀ (N (e.symm z))) (e q) :=
        ((normalPlaneLift_smooth n₀).of_le (by simp)).contDiffAt.comp _ normal
      have field : ContDiffAt ℝ 1 (fun z => F (e.symm z)) (e q) :=
        contDiffAt_const.clm_comp lift
      refine ⟨e, mem_chart_source ℂ q, (regular q _ inside).1.of_le (by norm_num),
        (regular q _ inside).2, field.congr_of_eventuallyEq ?_⟩
      exact Filter.Eventually.of_forall (fun z => same (e.symm z)))
  exact ⟨A, smooth, fun x => mem_closedBall_zero_iff.mp (bound x),
    fun q hq => (agrees q hq).trans (same q)⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.surfaceCartesian_opNorm_le_one
#print axioms TwoAxisHelicoid.local_surface_unit_time_orbit
#print axioms TwoAxisHelicoid.local_operator_radial_lifts
#print axioms TwoAxisHelicoid.local_normal_plane_lift_extension
