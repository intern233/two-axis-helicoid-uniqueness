import TwoAxisHelicoid.ThinSlabBallComponents
import TwoAxisHelicoid.MinimalSurfaceGenericRadii

/-!
# `(P★)` §1: Topological Facts T1, T2, T5, T6 (paired with `PStarDiskCrosscut` for T3–T4)

Completes `cm3-case-i-open-items.md` §1 alongside `TwoAxisHelicoid.PStarDiskCrosscut` (Facts T3 & T4):

* **T1** (`pstar_T1_closed_disk_boundary_circle`, `pstar_T1_generic_ball_components_are_disks`):
  generic transverse ball components of a minimal disk are closed topological disks whose
  frontiers are simple closed curves on `∂B_t`.
* **T2** (`pstar_T2_polar_radius_strictMono`, `pstar_T2_radial_graph_ball_intersection`,
  `pstar_T2_strip_subset_component`):
  every 2-valued sheet over `[r₀, R] × [-2π, 2π]` inside the cone `{|u| ≤ ρ}` with radial slope
  `≤ ε < 1` meets `B_t` (`2r₀ ≤ t ≤ R`) in one path-connected strip `{ρ < r*_t(θ)}` bounded by
  a continuous radial graph arc `α_i(t)`, hence `Σ_i ∩ B_t ⊆ Σ_{0,t}`.
* **T5** (`pstar_T5_far_component_in_Sigma0`):
  every far component `K ≠ Σ_{0, τ}` of `B_τ ∩ Σ` (`τ ≤ C₂ r₀`) meeting `Σ₀` lies inside `Σ₀`.
* **T6** (`pstar_T6_cone_opposite_ray_dist`, `pstar_T6_angular_crossing_length`,
  `pstar_T6_intrinsic_distance_bounds`):
  for any 1-Lipschitz curve `X : [0, L] → ℝ³`: exiting `B_{C₂ r₀}` costs `L ≥ C₂ r₀ - ‖X 0‖`,
  while entering `B_{4r₀}` or crossing a cone sheet `{|z| ≤ ρ}` across a half-turn `Δθ ≥ π`
  (in particular across `Σ_i` from `θ = 2π` to `θ = -2π`) costs `L ≥ ‖X 0‖ - 4r₀`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
section PStarTopology
open Complex Set Metric Topology Filter Function
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-! ## T1: Generic ball components are closed disks with Jordan-curve boundary -/

/-- From a closed-disk homeomorphism `closedBall (0:ℂ) 1 ≃ₜ closure U` matching `ball (0:ℂ) 1`
with the open set `U`, the boundary circle `sphere (0:ℂ) 1` is homeomorphic to `frontier U`. -/
theorem pstar_T1_closed_disk_boundary_circle {X : Type*} [TopologicalSpace X] {U : Set X}
    (openU : IsOpen U) (D : closedBall (0:ℂ) 1 ≃ₜ closure U)
    (hD : ∀ z : closedBall (0:ℂ) 1, z.1 ∈ ball (0:ℂ) 1 ↔ (D z).1 ∈ U) :
    Nonempty (sphere (0:ℂ) 1 ≃ₜ frontier U) := by
  have hfr_iff : ∀ z : closedBall (0:ℂ) 1, z.1 ∈ sphere (0:ℂ) 1 ↔ (D z).1 ∈ frontier U := by
    intro z
    have hnotball : z.1 ∈ sphere (0:ℂ) 1 ↔ z.1 ∉ ball (0:ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm, mem_ball_zero_iff, not_lt]
      exact ⟨fun h => h.ge, fun h => le_antisymm (mem_closedBall_zero_iff.mp z.2) h⟩
    rw [hnotball, frontier, openU.interior_eq]
    exact ⟨fun h => ⟨(D z).2, fun hU => h ((hD z).mpr hU)⟩,
      fun h hb => h.2 ((hD z).mp hb)⟩
  let toF : sphere (0:ℂ) 1 → frontier U := fun z =>
    ⟨(D ⟨z.1, sphere_subset_closedBall z.2⟩).1, (hfr_iff ⟨z.1, sphere_subset_closedBall z.2⟩).mp z.2⟩
  let invF : frontier U → sphere (0:ℂ) 1 := fun x =>
    ⟨(D.symm ⟨x.1, frontier_subset_closure x.2⟩).1,
      (hfr_iff (D.symm ⟨x.1, frontier_subset_closure x.2⟩)).mpr
        (by simpa only [Homeomorph.apply_symm_apply] using x.2)⟩
  refine ⟨{
    toFun := toF
    invFun := invF
    left_inv := fun z => by
      apply Subtype.ext
      change (D.symm ⟨(D ⟨z.1, sphere_subset_closedBall z.2⟩).1, _⟩).1 = z.1
      rw [Subtype.coe_eta, Homeomorph.symm_apply_apply]
    right_inv := fun x => by
      apply Subtype.ext
      change (D ⟨(D.symm ⟨x.1, frontier_subset_closure x.2⟩).1, _⟩).1 = x.1
      rw [Subtype.coe_eta, Homeomorph.apply_symm_apply]
    continuous_toFun := by
      refine Continuous.subtype_mk ?_ _
      exact continuous_subtype_val.comp
        (D.continuous.comp (continuous_inclusion sphere_subset_closedBall))
    continuous_invFun := by
      refine Continuous.subtype_mk ?_ _
      exact continuous_subtype_val.comp
        (D.symm.continuous.comp (continuous_inclusion frontier_subset_closure)) }⟩

/-- **Fact T1 (`cm3-case-i-open-items.md` §1).**
For a minimal disk `V` (`closedBall 0 1 ≃ₜ closure V`) and any radius interval `(r₁, r₂)` with
`frontier V` outside `closedBall c r₂`, there exists a generic transverse radius `t ∈ (r₁, r₂)`
such that every connected component `U` of `V ∩ X⁻¹(ball c t)` is an open topological disk whose
closure is homeomorphic to `closedBall (0:ℂ) 1` and whose frontier is a simple closed curve
(`sphere (0:ℂ) 1 ≃ₜ frontier U`) contained in `X⁻¹(sphere c t)`. -/
theorem pstar_T1_generic_ball_components_are_disks {M : Type*} [TopologicalSpace M]
    [T2Space M] [SecondCountableTopology M] [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ}
    (contY : Continuous Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {V : Set M} (openV : IsOpen V)
    (H : closedBall (0:ℂ) 1 ≃ₜ closure V)
    (hH : ∀ z : closedBall (0:ℂ) 1, z.1 ∈ ball (0:ℂ) 1 ↔ (H z).1 ∈ V)
    (c : SurfaceEuclideanSpace) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    (away : ∀ q ∈ frontier V, r₂ < dist (coordinateToEuclidean (Y q)) c) :
    ∃ t ∈ Ioo r₁ r₂,
      ∀ p ∈ V, coordinateToEuclidean (Y p) ∈ ball c t →
        let U := connectedComponentIn (V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball c t) p
        IsOpen U ∧ p ∈ U ∧ closure U ⊆ V ∧ IsCompact (closure U) ∧
          MapsTo (coordinateToEuclidean ∘ Y) U (ball c t) ∧
          (∀ q ∈ frontier U, coordinateToEuclidean (Y q) ∈ sphere c t) ∧
          (∃ D : closedBall (0:ℂ) 1 ≃ₜ closure U,
            ∀ z : closedBall (0:ℂ) 1, z.1 ∈ ball (0:ℂ) 1 ↔ (D z).1 ∈ U) ∧
          Nonempty (sphere (0:ℂ) 1 ≃ₜ frontier U) := by
  obtain ⟨t, htIoo, -, hcomp⟩ := thin_slab_transverse_subball_closed_disk_generic
    contY regular minimal openV H hH c hr₁ hr₁₂ away
  refine ⟨t, htIoo, fun p hpV hpBall => ?_⟩
  obtain ⟨hopen, hmem, hsub, hcompU, hmaps, hfr, ⟨D, hD⟩⟩ := hcomp p hpV hpBall
  exact ⟨hopen, hmem, hsub, hcompU, hmaps, hfr, ⟨D, hD⟩,
    pstar_T1_closed_disk_boundary_circle hopen D hD⟩

/-! ## T2: Radial-graph ball intersection of a 2-valued sheet -/

/-- Strict monotonicity of `ρ ↦ ρ² + u(ρ)²` under the cone bound `|u(ρ)| ≤ ρ` and radial slope
bound `|u'(ρ)| ≤ ε < 1`. -/
theorem pstar_T2_polar_radius_strictMono {u : ℝ → ℝ} {r₀ R ε : ℝ}
    (hr₀ : 0 < r₀) (hε : ε < 1)
    (hcont : ContinuousOn u (Icc r₀ R))
    (hdiff : ∀ ρ ∈ Ioo r₀ R, DifferentiableAt ℝ u ρ)
    (hcone : ∀ ρ ∈ Ioo r₀ R, |u ρ| ≤ ρ)
    (hslope : ∀ ρ ∈ Ioo r₀ R, |deriv u ρ| ≤ ε) :
    StrictMonoOn (fun ρ => ρ ^ 2 + u ρ ^ 2) (Icc r₀ R) := by
  let g : ℝ → ℝ := fun ρ => ρ ^ 2 + u ρ ^ 2
  have hg_cont : ContinuousOn g (Icc r₀ R) :=
    (continuousOn_id.pow 2).add (hcont.pow 2)
  have hg_deriv : ∀ ρ ∈ Ioo r₀ R, 0 < deriv g ρ := by
    intro ρ hρ
    have hd : HasDerivAt g (2 * ρ + 2 * u ρ * deriv u ρ) ρ := by
      have h1 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * ρ) ρ := by
        simpa using hasDerivAt_pow 2 ρ
      have h2 : HasDerivAt (fun x : ℝ => u x ^ 2) (2 * u ρ * deriv u ρ) ρ := by
        have := (hdiff ρ hρ).hasDerivAt.fun_pow 2
        simpa [mul_assoc] using this
      exact h1.fun_add h2
    rw [hd.deriv]
    have hρpos : 0 < ρ := lt_trans hr₀ hρ.1
    have hprod : |u ρ * deriv u ρ| ≤ ρ * ε := by
      rw [abs_mul]
      exact mul_le_mul (hcone ρ hρ) (hslope ρ hρ) (abs_nonneg _) hρpos.le
    have hlow : -(ρ * ε) ≤ u ρ * deriv u ρ := (abs_le.mp hprod).1
    nlinarith
  exact strictMonoOn_of_deriv_pos (convex_Icc r₀ R) hg_cont
    (by simpa [interior_Icc] using hg_deriv)

/-- **Fact T2 (`cm3-case-i-open-items.md` §1).**
For a 2-valued graph `u(ρ, θ)` on `[r₀, R] × [-2π, 2π]` inside the cone `|u| ≤ ρ` with radial slope
`≤ ε < 1` and any `t ∈ [2r₀, R]`:
1. There is a unique continuous radial graph `r* : [-2π, 2π] → (r₀, t]` solving
   `r*(θ)² + u(r*(θ), θ)² = t²`.
2. The open ball-intersection strip `{ρ² + u(ρ, θ)² < t²} = {ρ < r*(θ)}` is path-connected
   (hence connected).
3. The boundary intersection `{ρ² + u(ρ, θ)² = t²}` is the radial graph arc `{(r*(θ), θ)}`. -/
theorem pstar_T2_radial_graph_ball_intersection {u : ℝ → ℝ → ℝ} {r₀ R t ε : ℝ}
    (hr₀ : 0 < r₀) (ht_low : 2 * r₀ ≤ t) (ht_high : t ≤ R) (hε : ε < 1)
    (hcont : ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) (Icc r₀ R ×ˢ Icc (-2 * Real.pi) (2 * Real.pi)))
    (hdiff : ∀ θ ∈ Icc (-2 * Real.pi) (2 * Real.pi), ∀ ρ ∈ Ioo r₀ R,
      DifferentiableAt ℝ (fun r => u r θ) ρ)
    (hcone : ∀ θ ∈ Icc (-2 * Real.pi) (2 * Real.pi), ∀ ρ ∈ Icc r₀ R, |u ρ θ| ≤ ρ)
    (hslope : ∀ θ ∈ Icc (-2 * Real.pi) (2 * Real.pi), ∀ ρ ∈ Ioo r₀ R,
      |deriv (fun r => u r θ) ρ| ≤ ε) :
    let Dom := Icc r₀ R ×ˢ Icc (-2 * Real.pi) (2 * Real.pi)
    let Strip := {p ∈ Dom | p.1 ^ 2 + u p.1 p.2 ^ 2 < t ^ 2}
    let Bdry := {p ∈ Dom | p.1 ^ 2 + u p.1 p.2 ^ 2 = t ^ 2}
    ∃ rStar : ℝ → ℝ,
      ContinuousOn rStar (Icc (-2 * Real.pi) (2 * Real.pi)) ∧
      (∀ θ ∈ Icc (-2 * Real.pi) (2 * Real.pi),
        rStar θ ∈ Ioc r₀ t ∧ rStar θ ≤ R ∧ rStar θ ^ 2 + u (rStar θ) θ ^ 2 = t ^ 2) ∧
      (∀ θ ∈ Icc (-2 * Real.pi) (2 * Real.pi), ∀ ρ ∈ Icc r₀ R,
        ρ ^ 2 + u ρ θ ^ 2 < t ^ 2 ↔ ρ < rStar θ) ∧
      (∀ θ ∈ Icc (-2 * Real.pi) (2 * Real.pi), ∀ ρ ∈ Icc r₀ R,
        ρ ^ 2 + u ρ θ ^ 2 = t ^ 2 ↔ ρ = rStar θ) ∧
      IsPathConnected Strip ∧
      Bdry = (fun θ => (rStar θ, θ)) '' Icc (-2 * Real.pi) (2 * Real.pi) := by
  intro Dom Strip Bdry
  have hr₀R : r₀ ≤ R := by linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  have hslice_cont : ∀ θ ∈ Icc (-2 * Real.pi) (2 * Real.pi),
      ContinuousOn (fun ρ => u ρ θ) (Icc r₀ R) := fun θ hθ =>
    hcont.comp (continuousOn_id.prodMk continuousOn_const) (fun ρ hρ => ⟨hρ, hθ⟩)
  have hmono : ∀ θ ∈ Icc (-2 * Real.pi) (2 * Real.pi),
      StrictMonoOn (fun ρ => ρ ^ 2 + u ρ θ ^ 2) (Icc r₀ R) := fun θ hθ =>
    pstar_T2_polar_radius_strictMono hr₀ hε (hslice_cont θ hθ) (hdiff θ hθ)
      (fun ρ hρ => hcone θ hθ ρ (Ioo_subset_Icc_self hρ)) (hslope θ hθ)
  have hlow : ∀ θ ∈ Icc (-2 * Real.pi) (2 * Real.pi), r₀ ^ 2 + u r₀ θ ^ 2 < t ^ 2 := by
    intro θ hθ
    have hc := hcone θ hθ r₀ (left_mem_Icc.mpr hr₀R)
    have hsq : u r₀ θ ^ 2 ≤ r₀ ^ 2 := by
      rw [← sq_abs (u r₀ θ)]
      exact pow_le_pow_left₀ (abs_nonneg _) hc 2
    nlinarith
  have hhigh : ∀ θ ∈ Icc (-2 * Real.pi) (2 * Real.pi), t ^ 2 ≤ R ^ 2 + u R θ ^ 2 := by
    intro θ hθ
    nlinarith [sq_nonneg (u R θ)]
  have hex : ∀ θ ∈ Icc (-2 * Real.pi) (2 * Real.pi),
      ∃ r ∈ Icc r₀ R, r ^ 2 + u r θ ^ 2 = t ^ 2 := by
    intro θ hθ
    have hgc : ContinuousOn (fun ρ => ρ ^ 2 + u ρ θ ^ 2) (Icc r₀ R) :=
      (continuousOn_id.pow 2).add ((hslice_cont θ hθ).pow 2)
    exact intermediate_value_Icc hr₀R hgc ⟨(hlow θ hθ).le, hhigh θ hθ⟩
  let rFun : ℝ → ℝ := fun θ =>
    if hθ : θ ∈ Icc (-2 * Real.pi) (2 * Real.pi) then (hex θ hθ).choose else r₀
  have hrMem : ∀ θ ∈ Icc (-2 * Real.pi) (2 * Real.pi), rFun θ ∈ Icc r₀ R := by
    intro θ hθ; simp only [rFun, hθ, ↓reduceDIte]; exact (hex θ hθ).choose_spec.1
  have hrEq : ∀ θ ∈ Icc (-2 * Real.pi) (2 * Real.pi),
      rFun θ ^ 2 + u (rFun θ) θ ^ 2 = t ^ 2 := by
    intro θ hθ; simp only [rFun, hθ, ↓reduceDIte]; exact (hex θ hθ).choose_spec.2
  have hrIoc : ∀ θ ∈ Icc (-2 * Real.pi) (2 * Real.pi), rFun θ ∈ Ioc r₀ t := by
    intro θ hθ
    have hm := hrMem θ hθ; have heq := hrEq θ hθ
    refine ⟨lt_of_le_of_ne hm.1 fun h0 => ?_, ?_⟩
    · have := hlow θ hθ; rw [h0, heq] at this; exact lt_irrefl _ this
    · have hsq : rFun θ ^ 2 ≤ t ^ 2 := by nlinarith [sq_nonneg (u (rFun θ) θ)]
      nlinarith [hr₀, ht_low]
  have hlt_iff : ∀ θ ∈ Icc (-2 * Real.pi) (2 * Real.pi), ∀ ρ ∈ Icc r₀ R,
      ρ ^ 2 + u ρ θ ^ 2 < t ^ 2 ↔ ρ < rFun θ := fun θ hθ ρ hρ => by
    rw [← hrEq θ hθ]; exact (hmono θ hθ).lt_iff_lt hρ (hrMem θ hθ)
  have heq_iff : ∀ θ ∈ Icc (-2 * Real.pi) (2 * Real.pi), ∀ ρ ∈ Icc r₀ R,
      ρ ^ 2 + u ρ θ ^ 2 = t ^ 2 ↔ ρ = rFun θ := fun θ hθ ρ hρ =>
    ⟨fun h => (hmono θ hθ).injOn hρ (hrMem θ hθ) (h.trans (hrEq θ hθ).symm),
      fun h => h ▸ hrEq θ hθ⟩
  have hrCont : ContinuousOn rFun (Icc (-2 * Real.pi) (2 * Real.pi)) := by
    intro θ₀ hθ₀
    rw [Metric.continuousWithinAt_iff]; intro δ hδ
    have hm0 := hrMem θ₀ hθ₀
    have hFcont : ContinuousOn (fun p : ℝ × ℝ => p.1 ^ 2 + u p.1 p.2 ^ 2) Dom :=
      (continuousOn_fst.pow 2).add (hcont.pow 2)
    let r₁ := max r₀ (rFun θ₀ - δ / 2)
    have hr₁_lt : r₁ < rFun θ₀ := max_lt (hrIoc θ₀ hθ₀).1 (by linarith)
    have hr₁_mem : r₁ ∈ Icc r₀ R := ⟨le_max_left _ _, hr₁_lt.le.trans hm0.2⟩
    have hval₁ : r₁ ^ 2 + u r₁ θ₀ ^ 2 < t ^ 2 := (hlt_iff θ₀ hθ₀ r₁ hr₁_mem).mpr hr₁_lt
    have hcont₁ : ContinuousWithinAt (fun θ => r₁ ^ 2 + u r₁ θ ^ 2)
        (Icc (-2 * Real.pi) (2 * Real.pi)) θ₀ :=
      (hFcont (r₁, θ₀) ⟨hr₁_mem, hθ₀⟩).comp
        (continuousWithinAt_const.prodMk continuousWithinAt_id)
        (fun θ hθ => ⟨hr₁_mem, hθ⟩)
    obtain ⟨η₁, hη₁, hnb₁⟩ := Metric.continuousWithinAt_iff.mp hcont₁
      (t ^ 2 - (r₁ ^ 2 + u r₁ θ₀ ^ 2)) (sub_pos.mpr hval₁)
    have hupper : ∃ η₂ > 0, ∀ θ ∈ Icc (-2 * Real.pi) (2 * Real.pi),
        dist θ θ₀ < η₂ → rFun θ < rFun θ₀ + δ := by
      by_cases htop : rFun θ₀ = R
      · exact ⟨1, zero_lt_one, fun θ hθ _ => by linarith [(hrMem θ hθ).2]⟩
      · have hltR : rFun θ₀ < R := lt_of_le_of_ne hm0.2 htop
        let r₂ := min R (rFun θ₀ + δ / 2)
        have hr₂_gt : rFun θ₀ < r₂ := lt_min hltR (by linarith)
        have hr₂_mem : r₂ ∈ Icc r₀ R := ⟨hm0.1.trans hr₂_gt.le, min_le_left _ _⟩
        have hval₂ : t ^ 2 < r₂ ^ 2 + u r₂ θ₀ ^ 2 := by
          rw [← hrEq θ₀ hθ₀]; exact hmono θ₀ hθ₀ hm0 hr₂_mem hr₂_gt
        have hcont₂ : ContinuousWithinAt (fun θ => r₂ ^ 2 + u r₂ θ ^ 2)
            (Icc (-2 * Real.pi) (2 * Real.pi)) θ₀ :=
          (hFcont (r₂, θ₀) ⟨hr₂_mem, hθ₀⟩).comp
            (continuousWithinAt_const.prodMk continuousWithinAt_id)
            (fun θ hθ => ⟨hr₂_mem, hθ⟩)
        obtain ⟨η₂, hη₂, hnb₂⟩ := Metric.continuousWithinAt_iff.mp hcont₂
          (r₂ ^ 2 + u r₂ θ₀ ^ 2 - t ^ 2) (sub_pos.mpr hval₂)
        refine ⟨η₂, hη₂, fun θ hθ hdist => ?_⟩
        have hgt : t ^ 2 < r₂ ^ 2 + u r₂ θ ^ 2 := by
          have hd := hnb₂ hθ hdist; rw [Real.dist_eq] at hd; linarith [(abs_lt.mp hd).1]
        have hrlt : rFun θ < r₂ := by
          by_contra hge; push Not at hge
          have hle := (hmono θ hθ).monotoneOn hr₂_mem (hrMem θ hθ) hge
          rw [hrEq θ hθ] at hle; linarith
        exact (lt_of_lt_of_le hrlt (min_le_right _ _)).trans (by linarith)
    obtain ⟨η₂, hη₂, hnb₂⟩ := hupper
    refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun θ hθ hdist => ?_⟩
    have hlt₁ : r₁ ^ 2 + u r₁ θ ^ 2 < t ^ 2 := by
      have hd := hnb₁ hθ (lt_of_lt_of_le hdist (min_le_left _ _))
      rw [Real.dist_eq] at hd; linarith [(abs_lt.mp hd).2]
    have hlow' : r₁ < rFun θ := (hlt_iff θ hθ r₁ hr₁_mem).mp hlt₁
    have hup' : rFun θ < rFun θ₀ + δ := hnb₂ θ hθ (lt_of_lt_of_le hdist (min_le_right _ _))
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [le_max_right r₀ (rFun θ₀ - δ / 2)], by linarith⟩
  have hpath : IsPathConnected Strip := by
    refine ⟨(r₀, 0), ⟨⟨left_mem_Icc.mpr hr₀R, ⟨by linarith, by linarith⟩⟩,
        hlow 0 ⟨by linarith, by linarith⟩⟩, fun p hp => ?_⟩
    have hp1 : p.1 ∈ Icc r₀ R := hp.1.1
    have hp2 : p.2 ∈ Icc (-2 * Real.pi) (2 * Real.pi) := hp.1.2
    have hpr : p.1 < rFun p.2 := (hlt_iff p.2 hp2 p.1 hp1).mp hp.2
    have hjoin1 : JoinedIn Strip (r₀, 0) (r₀, p.2) := by
      refine ⟨⟨⟨fun s => (r₀, (s : ℝ) * p.2),
        continuous_const.prodMk (continuous_subtype_val.mul continuous_const)⟩,
        by simp, by simp⟩, fun s => ?_⟩
      have hθs : (s : ℝ) * p.2 ∈ Icc (-2 * Real.pi) (2 * Real.pi) := by
        constructor <;> nlinarith [hp2.1, hp2.2, s.2.1, s.2.2]
      exact ⟨⟨left_mem_Icc.mpr hr₀R, hθs⟩, hlow _ hθs⟩
    have hjoin2 : JoinedIn Strip (r₀, p.2) p := by
      refine ⟨⟨⟨fun s => ((1 - (s : ℝ)) * r₀ + (s : ℝ) * p.1, p.2),
        (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
          (continuous_subtype_val.mul continuous_const)).prodMk continuous_const⟩,
        by simp, by simp⟩, fun s => ?_⟩
      have hρ_lo : r₀ ≤ (1 - (s : ℝ)) * r₀ + (s : ℝ) * p.1 := by nlinarith [hp1.1, s.2.1, s.2.2]
      have hρ_hi : (1 - (s : ℝ)) * r₀ + (s : ℝ) * p.1 ≤ p.1 := by nlinarith [hp1.1, s.2.1, s.2.2]
      have hρ_mem : (1 - (s : ℝ)) * r₀ + (s : ℝ) * p.1 ∈ Icc r₀ R := ⟨hρ_lo, hρ_hi.trans hp1.2⟩
      exact ⟨⟨hρ_mem, hp2⟩, (hlt_iff p.2 hp2 _ hρ_mem).mpr (lt_of_le_of_lt hρ_hi hpr)⟩
    exact hjoin1.trans hjoin2
  have hbdry : Bdry = (fun θ => (rFun θ, θ)) '' Icc (-2 * Real.pi) (2 * Real.pi) := by
    ext ⟨ρ, θ⟩
    constructor
    · rintro ⟨⟨hρ, hθ⟩, heq⟩; exact ⟨θ, hθ, Prod.ext ((heq_iff θ hθ ρ hρ).mp heq).symm rfl⟩
    · rintro ⟨θ', hθ', hpair⟩
      rcases Prod.ext_iff.mp hpair with ⟨rfl, rfl⟩
      exact ⟨⟨hrMem θ' hθ', hθ'⟩, hrEq θ' hθ'⟩
  exact ⟨rFun, hrCont, fun θ hθ => ⟨hrIoc θ hθ, (hrMem θ hθ).2, hrEq θ hθ⟩,
    hlt_iff, heq_iff, hpath, hbdry⟩

/-- Surface consequence of T2: if a connected strip `S ⊆ V ∩ X⁻¹(ball 0 t)` meets the component
`Σ_{0,t}`, then `S ⊆ Σ_{0,t}`. -/
theorem pstar_T2_strip_subset_component {M : Type*} [TopologicalSpace M]
    {V : Set M} {X : M → SurfaceEuclideanSpace} {t : ℝ} {p₀ : M} {S : Set M}
    (hS_conn : IsPreconnected S) (hS_sub : S ⊆ V ∩ X ⁻¹' ball 0 t)
    (hmeet : (S ∩ connectedComponentIn (V ∩ X ⁻¹' ball 0 t) p₀).Nonempty) :
    S ⊆ connectedComponentIn (V ∩ X ⁻¹' ball 0 t) p₀ := by
  obtain ⟨q, hqS, hqC⟩ := hmeet
  rw [connectedComponentIn_eq hqC]
  exact hS_conn.subset_connectedComponentIn hqS hS_sub

/-! ## T5: Far components meeting `Σ₀` lie in `Σ₀` -/

/-- **Fact T5 (`cm3-case-i-open-items.md` §1).**
Let `τ ∈ (2r₀, C₂ r₀]`. If `Σ_i ∩ B_τ ⊆ Σ_{0, τ}` and `ν ⊆ Σ_{0, τ}`, then every connected
component `K ≠ Σ_{0, τ}` of `V ∩ X⁻¹(ball 0 τ)` that meets `Σ₀` (a connected component of
`Σ_{0, C₂ r₀} \ (Σ₁ ∪ Σ₂ ∪ ν)`) lies entirely inside `Σ₀`. -/
theorem pstar_T5_far_component_in_Sigma0 {M : Type*} [TopologicalSpace M]
    {V : Set M} {X : M → SurfaceEuclideanSpace} {τ R : ℝ} (hτR : τ ≤ R)
    {p₀ : M} {S₁ S₂ ν S₀ K : Set M}
    (hS₀ : ∃ p ∈ connectedComponentIn (V ∩ X ⁻¹' ball 0 R) p₀ \ (S₁ ∪ S₂ ∪ ν),
      S₀ = connectedComponentIn (connectedComponentIn (V ∩ X ⁻¹' ball 0 R) p₀ \ (S₁ ∪ S₂ ∪ ν)) p)
    (hS₁ : S₁ ∩ (V ∩ X ⁻¹' ball 0 τ) ⊆ connectedComponentIn (V ∩ X ⁻¹' ball 0 τ) p₀)
    (hS₂ : S₂ ∩ (V ∩ X ⁻¹' ball 0 τ) ⊆ connectedComponentIn (V ∩ X ⁻¹' ball 0 τ) p₀)
    (hν : ν ⊆ connectedComponentIn (V ∩ X ⁻¹' ball 0 τ) p₀)
    (hK_comp : ∃ q ∈ V ∩ X ⁻¹' ball 0 τ, K = connectedComponentIn (V ∩ X ⁻¹' ball 0 τ) q)
    (hK_ne : K ≠ connectedComponentIn (V ∩ X ⁻¹' ball 0 τ) p₀)
    (hmeet : (K ∩ S₀).Nonempty) :
    K ⊆ S₀ := by
  obtain ⟨p, -, rfl⟩ := hS₀
  obtain ⟨q, -, rfl⟩ := hK_comp
  obtain ⟨z, hzK, hzS₀⟩ := hmeet
  set BR := connectedComponentIn (V ∩ X ⁻¹' ball 0 R) p₀
  set Bτ := connectedComponentIn (V ∩ X ⁻¹' ball 0 τ) p₀
  have hK_disj_Bτ : Disjoint (connectedComponentIn (V ∩ X ⁻¹' ball 0 τ) q) Bτ :=
    disjoint_left.mpr fun x hxK hxBτ =>
      hK_ne ((connectedComponentIn_eq hxK).trans (connectedComponentIn_eq hxBτ).symm)
  have hK_sub_Bτ : connectedComponentIn (V ∩ X ⁻¹' ball 0 τ) q ⊆ V ∩ X ⁻¹' ball 0 τ :=
    connectedComponentIn_subset _ _
  have hK_misses : Disjoint (connectedComponentIn (V ∩ X ⁻¹' ball 0 τ) q) (S₁ ∪ S₂ ∪ ν) := by
    rw [disjoint_left]; intro x hxK hxB
    rcases hxB with (hx1 | hx2) | hxν
    · exact disjoint_left.mp hK_disj_Bτ hxK (hS₁ ⟨hx1, hK_sub_Bτ hxK⟩)
    · exact disjoint_left.mp hK_disj_Bτ hxK (hS₂ ⟨hx2, hK_sub_Bτ hxK⟩)
    · exact disjoint_left.mp hK_disj_Bτ hxK (hν hxν)
  have hK_sub_BR : connectedComponentIn (V ∩ X ⁻¹' ball 0 τ) q ⊆ V ∩ X ⁻¹' ball 0 R :=
    hK_sub_Bτ.trans (inter_subset_inter_right V (preimage_mono (ball_subset_ball hτR)))
  have hzBR : z ∈ BR := (connectedComponentIn_subset _ _ hzS₀).1
  have hK_sub_compBR : connectedComponentIn (V ∩ X ⁻¹' ball 0 τ) q ⊆ BR := by
    dsimp only [BR]
    rw [connectedComponentIn_eq hzBR]
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hzK hK_sub_BR
  rw [connectedComponentIn_eq hzS₀]
  exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hzK
    (fun x hx => ⟨hK_sub_compBR hx, disjoint_left.mp hK_misses hx⟩)

/-! ## T6: Intrinsic distance lower bounds to `V` and `Σ \ Σ_{0, C₂ r₀}` -/

/-- **Cone opposite-ray inequality:** for two points `p, q ∈ ℝ³` inside the cone `{|z| ≤ ρ}` lying
on opposite horizontal rays (`θ_q = θ_p - π`), `dist p q ≥ ‖p‖` (in fact `‖p - q‖² ≥ ‖p‖² + ‖q‖²`). -/
theorem pstar_T6_cone_opposite_ray_dist {p q : SurfaceEuclideanSpace} {r₁ r₂ θ : ℝ}
    (hr₁ : 0 ≤ r₁)
    (hp0 : p 0 = r₁ * Real.cos θ) (hp1 : p 1 = r₁ * Real.sin θ) (hp2 : |p 2| ≤ r₁)
    (hq0 : q 0 = r₂ * Real.cos (θ - Real.pi)) (hq1 : q 1 = r₂ * Real.sin (θ - Real.pi))
    (hq2 : |q 2| ≤ r₂) :
    ‖p‖ ≤ dist p q := by
  have hcs := Real.cos_sq_add_sin_sq θ
  have hcos : Real.cos (θ - Real.pi) = -Real.cos θ := Real.cos_sub_pi θ
  have hsin : Real.sin (θ - Real.pi) = -Real.sin θ := Real.sin_sub_pi θ
  have hprod : p 2 * q 2 ≤ r₁ * r₂ :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul hp2 hq2 (abs_nonneg _) hr₁)
  have hp_sq : ‖p‖ ^ 2 = r₁ ^ 2 + p 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, hp0, hp1]
    calc (r₁ * Real.cos θ) ^ 2 + (r₁ * Real.sin θ) ^ 2 + p 2 ^ 2
        = r₁ ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) + p 2 ^ 2 := by ring
      _ = r₁ ^ 2 + p 2 ^ 2 := by rw [hcs, mul_one]
  have hd_sq : dist p q ^ 2 = (r₁ + r₂) ^ 2 + (p 2 - q 2) ^ 2 := by
    rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, hp0, hp1, hq0, hq1,
      hcos, hsin]
    calc (r₁ * Real.cos θ - r₂ * -Real.cos θ) ^ 2 +
          (r₁ * Real.sin θ - r₂ * -Real.sin θ) ^ 2 + (p 2 - q 2) ^ 2
        = (r₁ + r₂) ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) + (p 2 - q 2) ^ 2 := by ring
      _ = (r₁ + r₂) ^ 2 + (p 2 - q 2) ^ 2 := by rw [hcs, mul_one]
  have hsq_le : ‖p‖ ^ 2 ≤ dist p q ^ 2 := by
    rw [hp_sq, hd_sq]
    nlinarith [sq_nonneg r₂, sq_nonneg (q 2)]
  nlinarith [norm_nonneg p, dist_nonneg (x := p) (y := q)]

/-- Crossing a 2-turn polar strip (`θ` changing from `2π` to `-2π`) while staying at horizontal
radius `ρ ≥ ρ'` costs Euclidean path length at least `8 ρ'`, via four opposite-ray steps of `π`. -/
theorem pstar_T6_angular_crossing_length {L ρ' : ℝ} (hρ' : 0 ≤ ρ')
    {ρ θ : ℝ → ℝ} {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ ≤ L)
    (hθ_cont : ContinuousOn θ (Icc t₁ t₂))
    (hρ_ge : ∀ s ∈ Icc t₁ t₂, ρ' ≤ ρ s)
    (hθ_start : θ t₁ = 2 * Real.pi) (hθ_end : θ t₂ = -2 * Real.pi)
    {X : ℝ → SurfaceEuclideanSpace}
    (hproj : ∀ s ∈ Icc t₁ t₂, X s 0 = ρ s * Real.cos (θ s) ∧ X s 1 = ρ s * Real.sin (θ s))
    (hlip : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, dist (X s) (X t) ≤ |s - t|) :
    8 * ρ' ≤ t₂ - t₁ := by
  have hpi := Real.pi_pos
  have hopp : ∀ s a : ℝ, s ∈ Icc t₁ t₂ → a ∈ Icc t₁ t₂ → θ a = θ s - Real.pi →
      2 * ρ' ≤ dist (X s) (X a) := by
    intro s a hs ha hdiff
    have h0 := hproj s hs; have h1 := hproj a ha
    have hsq : (X s 0 - X a 0) ^ 2 + (X s 1 - X a 1) ^ 2 = (ρ s + ρ a) ^ 2 := by
      rw [h0.1, h0.2, h1.1, h1.2, hdiff, Real.cos_sub_pi, Real.sin_sub_pi]
      calc (ρ s * Real.cos (θ s) - ρ a * -Real.cos (θ s)) ^ 2 +
            (ρ s * Real.sin (θ s) - ρ a * -Real.sin (θ s)) ^ 2
          = (ρ s + ρ a) ^ 2 * (Real.cos (θ s) ^ 2 + Real.sin (θ s) ^ 2) := by ring
        _ = (ρ s + ρ a) ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    have hdist_sq : (ρ s + ρ a) ^ 2 ≤ dist (X s) (X a) ^ 2 := by
      rw [← hsq, dist_eq_norm, EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_three, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (X s 2 - X a 2)]
    have hsq2 : (2 * ρ') ^ 2 ≤ dist (X s) (X a) ^ 2 :=
      (pow_le_pow_left₀ (by positivity) (by linarith [hρ_ge s hs, hρ_ge a ha]) 2).trans hdist_sq
    nlinarith [dist_nonneg (x := X s) (y := X a)]
  obtain ⟨s₃, hs₃_mem, hθs₃⟩ := intermediate_value_Icc' ht₁₂ hθ_cont
    (show -Real.pi ∈ Icc (θ t₂) (θ t₁) by rw [hθ_start, hθ_end]; constructor <;> linarith)
  obtain ⟨s₂, hs₂_mem, hθs₂⟩ := intermediate_value_Icc' hs₃_mem.1
    (hθ_cont.mono (Icc_subset_Icc le_rfl hs₃_mem.2))
    (show (0 : ℝ) ∈ Icc (θ s₃) (θ t₁) by rw [hθ_start, hθs₃]; constructor <;> linarith)
  obtain ⟨s₁, hs₁_mem, hθs₁⟩ := intermediate_value_Icc' hs₂_mem.1
    (hθ_cont.mono (Icc_subset_Icc le_rfl (hs₂_mem.2.trans hs₃_mem.2)))
    (show Real.pi ∈ Icc (θ s₂) (θ t₁) by rw [hθ_start, hθs₂]; constructor <;> linarith)
  have hs₁_Icc : s₁ ∈ Icc t₁ t₂ := ⟨hs₁_mem.1, hs₁_mem.2.trans (hs₂_mem.2.trans hs₃_mem.2)⟩
  have hs₂_Icc : s₂ ∈ Icc t₁ t₂ := ⟨hs₂_mem.1, hs₂_mem.2.trans hs₃_mem.2⟩
  have hsubL : Icc t₁ t₂ ⊆ Icc 0 L := Icc_subset_Icc ht₁ ht₂
  have hd1 := (hopp t₁ s₁ (left_mem_Icc.mpr ht₁₂) hs₁_Icc (by rw [hθ_start, hθs₁]; ring)).trans
    (hlip t₁ (hsubL (left_mem_Icc.mpr ht₁₂)) s₁ (hsubL hs₁_Icc))
  have hd2 := (hopp s₁ s₂ hs₁_Icc hs₂_Icc (by rw [hθs₁, hθs₂]; ring)).trans
    (hlip s₁ (hsubL hs₁_Icc) s₂ (hsubL hs₂_Icc))
  have hd3 := (hopp s₂ s₃ hs₂_Icc hs₃_mem (by rw [hθs₂, hθs₃]; ring)).trans
    (hlip s₂ (hsubL hs₂_Icc) s₃ (hsubL hs₃_mem))
  have hd4 := (hopp s₃ t₂ hs₃_mem (right_mem_Icc.mpr ht₁₂) (by rw [hθs₃, hθ_end]; ring)).trans
    (hlip s₃ (hsubL hs₃_mem) t₂ (hsubL (right_mem_Icc.mpr ht₁₂)))
  rw [abs_of_nonpos (sub_nonpos.mpr hs₁_mem.1)] at hd1
  rw [abs_of_nonpos (sub_nonpos.mpr hs₁_mem.2)] at hd2
  rw [abs_of_nonpos (sub_nonpos.mpr hs₂_mem.2)] at hd3
  rw [abs_of_nonpos (sub_nonpos.mpr hs₃_mem.2)] at hd4
  linarith

/-- **Fact T6 (`cm3-case-i-open-items.md` §1).**
For any 1-Lipschitz curve `X : [0, L] → ℝ³`:
1. *(Exiting `B_{C₂ r₀}`)* If `‖X L‖ ≥ C₂ r₀`, then `L ≥ C₂ r₀ - ‖X 0‖`.
2. *(Reaching `V` inside `Σ_{0, C₂ r₀}`)* If either:
   - `X` visits `closedBall 0 (4 * r₀)` at some `t₀ ∈ [0, L]`, OR
   - `X` crosses a cone sheet `{|z| ≤ ρ}` across `[t₁, t₂] ⊆ [0, L]` with `θ t₁ = 2π`, `θ t₂ = -2π`,
   then `L ≥ ‖X 0‖ - 4 * r₀` (and in the crossing case `L ≥ ‖X 0‖` outright via the opposite-ray
   cone inequality). -/
theorem pstar_T6_intrinsic_distance_bounds {L r₀ C₂ : ℝ} (hL : 0 ≤ L) (hr₀ : 0 ≤ r₀)
    {X : ℝ → SurfaceEuclideanSpace}
    (hlip : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, dist (X s) (X t) ≤ |s - t|) :
    (C₂ * r₀ ≤ ‖X L‖ → C₂ * r₀ - ‖X 0‖ ≤ L) ∧
    ((∃ t₀ ∈ Icc 0 L, ‖X t₀‖ ≤ 4 * r₀) ∨
      (∃ t₁ t₂ : ℝ, ∃ ρ θ : ℝ → ℝ,
        0 ≤ t₁ ∧ t₁ ≤ t₂ ∧ t₂ ≤ L ∧
        ContinuousOn θ (Icc t₁ t₂) ∧
        (∀ s ∈ Icc t₁ t₂, 0 ≤ ρ s) ∧
        (∀ s ∈ Icc t₁ t₂, |X s 2| ≤ ρ s) ∧
        θ t₁ = 2 * Real.pi ∧ θ t₂ = -2 * Real.pi ∧
        (∀ s ∈ Icc t₁ t₂, X s 0 = ρ s * Real.cos (θ s) ∧ X s 1 = ρ s * Real.sin (θ s))) →
      ‖X 0‖ - 4 * r₀ ≤ L) := by
  constructor
  · intro hfar
    have h1 := hlip 0 (left_mem_Icc.mpr hL) L (right_mem_Icc.mpr hL)
    rw [abs_of_nonpos (by linarith), neg_sub] at h1
    have h2 : ‖X L‖ - ‖X 0‖ ≤ dist (X 0) (X L) := by
      rw [dist_eq_norm, norm_sub_rev]; exact norm_sub_norm_le (X L) (X 0)
    linarith
  · rintro (⟨t₀, ht₀, hball⟩ | ⟨t₁, t₂, ρ, θ, ht₁, ht₁₂, ht₂, hθ_cont, hρ_nn, hcone,
        hθ_start, hθ_end, hproj⟩)
    · have h1 := hlip 0 (left_mem_Icc.mpr hL) t₀ ht₀
      rw [abs_of_nonpos (by linarith [ht₀.1]), neg_sub] at h1
      have h2 : ‖X 0‖ - ‖X t₀‖ ≤ dist (X 0) (X t₀) := by
        rw [dist_eq_norm]; exact norm_sub_norm_le (X 0) (X t₀)
      linarith [ht₀.2]
    · obtain ⟨s₁, hs₁, hθs₁⟩ := intermediate_value_Icc' ht₁₂ hθ_cont
        (show Real.pi ∈ Icc (θ t₂) (θ t₁) by
          rw [hθ_start, hθ_end]; constructor <;> linarith [Real.pi_pos])
      have hsubL : Icc t₁ t₂ ⊆ Icc 0 L := Icc_subset_Icc ht₁ ht₂
      have ht₁_mem : t₁ ∈ Icc t₁ t₂ := left_mem_Icc.mpr ht₁₂
      have hopp : ‖X t₁‖ ≤ dist (X t₁) (X s₁) := by
        have hdiff : θ s₁ = θ t₁ - Real.pi := by rw [hθ_start, hθs₁]; ring
        exact pstar_T6_cone_opposite_ray_dist (hρ_nn t₁ ht₁_mem)
          (hproj t₁ ht₁_mem).1 (hproj t₁ ht₁_mem).2 (hcone t₁ ht₁_mem)
          (hdiff ▸ (hproj s₁ hs₁).1) (hdiff ▸ (hproj s₁ hs₁).2) (hcone s₁ hs₁)
      have hstep1 := hlip 0 (left_mem_Icc.mpr hL) t₁ (hsubL ht₁_mem)
      rw [abs_of_nonpos (by linarith), neg_sub] at hstep1
      have hstep2 := hlip t₁ (hsubL ht₁_mem) s₁ (hsubL hs₁)
      rw [abs_of_nonpos (sub_nonpos.mpr hs₁.1), neg_sub] at hstep2
      have htri : ‖X 0‖ - ‖X t₁‖ ≤ dist (X 0) (X t₁) := by
        rw [dist_eq_norm]; exact norm_sub_norm_le (X 0) (X t₁)
      linarith [hs₁.2]

end PStarTopology
end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.pstar_T1_closed_disk_boundary_circle
#print axioms TwoAxisHelicoid.pstar_T1_generic_ball_components_are_disks
#print axioms TwoAxisHelicoid.pstar_T2_polar_radius_strictMono
#print axioms TwoAxisHelicoid.pstar_T2_radial_graph_ball_intersection
#print axioms TwoAxisHelicoid.pstar_T2_strip_subset_component
#print axioms TwoAxisHelicoid.pstar_T5_far_component_in_Sigma0
#print axioms TwoAxisHelicoid.pstar_T6_cone_opposite_ray_dist
#print axioms TwoAxisHelicoid.pstar_T6_angular_crossing_length
#print axioms TwoAxisHelicoid.pstar_T6_intrinsic_distance_bounds
