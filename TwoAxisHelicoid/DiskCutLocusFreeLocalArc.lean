import TwoAxisHelicoid.DiskCutLocusFreeLocalHopfRinow
import TwoAxisHelicoid.DiskCutLocusFreeArc

/-!
# The cut locus inside a compact Jordan domain bounded by two minimizing geodesics

Refines `TwoAxisHelicoid.disk_cut_free_arc_contradiction` by dropping the global distance-ball bound
`∀ y ∈ closure Ω, d(p, y) < ρ₁` (with `ρ₁ < R` for a compact distance ball `B̄_R(p)`). Instead,
using only that `closure Ω` is compact (for a Jordan domain `Ω` inside a topological disk) and
`B̄_R(p)` is compact for some `R > ρx`, we work on the open exponential domain `expDomain g p`
with cut-time cap `ρ₁ := max (max_{closure Ω} d(p, ·)) R + 1`, using compactness continuation
(`disk_cut_free_local_mem_expDomain_of_compact`, `disk_cut_free_local_mem_expDomain_of_tendsto_in_compact`)
and backwards Hopf–Rinow inside `closure Ω` (`disk_cut_free_local_exists_min_in_closure`).
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Bundle Manifold Complex Filter Metric Topology Real
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)] [PreconnectedSpace M]

/-- The cut time in direction `θ`, capped at `ρ₁`, requiring membership in `expDomain g p`. -/
def diskCutFreeLocalCutTime (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M) (ρ₁ θ : ℝ) : ℝ :=
  sSup {t : ℝ | t ∈ Icc (0:ℝ) ρ₁ ∧ normalFrame g p (t • diskCutFreeDir θ) ∈ expDomain g p ∧
    DiskCutFreeMinimizing g p (t • diskCutFreeDir θ)}

/-- **No compact Jordan domain bounded by two minimizing geodesics (without a global distance-ball
bound on `closure Ω`).** -/
theorem disk_cut_free_local_arc_contradiction (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M)
    {R ρx α β : ℝ}
    (compact : IsCompact {x | riemannianEDistOf g p x ≤ ENNReal.ofReal R})
    (nonpositive : ∀ (x : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Z Z) v ≤ 0)
    (hρx : 0 < ρx) (hρxR : ρx < R) (hαβ : α < β) (hβα : β < α + 2 * π)
    (minα : DiskCutFreeMinimizing g p (ρx • diskCutFreeDir α))
    (minβ : DiskCutFreeMinimizing g p (ρx • diskCutFreeDir β))
    (meet : framedExpMap g p (ρx • diskCutFreeDir α) = framedExpMap g p (ρx • diskCutFreeDir β))
    {Ω : Set M} (openΩ : IsOpen Ω) (compactΩ : IsCompact (closure Ω))
    (edge : ∀ y ∈ frontier Ω, ∃ σ ∈ Icc (0:ℝ) 1,
      y = framedExpMap g p (σ • (ρx • diskCutFreeDir α)) ∨
        y = framedExpMap g p (σ • (ρx • diskCutFreeDir β)))
    (front_mem : ∀ σ ∈ Icc (0:ℝ) 1,
      framedExpMap g p (σ • (ρx • diskCutFreeDir α)) ∈ frontier Ω ∧
        framedExpMap g p (σ • (ρx • diskCutFreeDir β)) ∈ frontier Ω)
    (sector : ∃ ε > 0, ∀ θ ∈ Ioo α β, ∀ t ∈ Ioo (0:ℝ) ε,
      framedExpMap g p (t • diskCutFreeDir θ) ∈ Ω)
    (jordan : ∀ (ψ : ℝ → M) (s t : ℝ), s < t → ContinuousOn ψ (Icc s t) → InjOn ψ (Ico s t) →
      ψ s = ψ t → ψ '' Icc s t ⊆ closure Ω →
      ∃ Ω' : Set M, IsOpen Ω' ∧ Ω'.Nonempty ∧ Ω' ⊆ closure Ω ∧
        frontier Ω' ⊆ ψ '' Icc s t ∧ p ∉ Ω') :
    False := by
  classical
  set a : ℂ := ρx • diskCutFreeDir α with ha_def
  set b : ℂ := ρx • diskCutFreeDir β with hb_def
  have hR_pos : 0 < R := hρx.trans hρxR
  have aR : a ∈ ball (0:ℂ) R := by
    rw [ha_def, mem_ball_zero_iff, disk_cut_free_smul_dir_norm hρx.le]; exact hρxR
  have bR : b ∈ ball (0:ℂ) R := by
    rw [hb_def, mem_ball_zero_iff, disk_cut_free_smul_dir_norm hρx.le]; exact hρxR
  have ha_dom : normalFrame g p a ∈ expDomain g p := disk_cut_free_domain g p compact aR
  have hb_dom : normalFrame g p b ∈ expDomain g p := disk_cut_free_domain g p compact bR
  have closeαβ : |α - β| < 2 * π := by
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hαβ)]; linarith
  have hab : a ≠ b := fun e => hαβ.ne (disk_cut_free_smul_dir_inj hρx closeαβ e)
  have hp_fr : p ∈ frontier Ω := by
    have h := (front_mem 0 ⟨le_rfl, zero_le_one⟩).1
    rwa [zero_smul, disk_cut_free_exp_zero] at h
  have hp_cl : p ∈ closure Ω := frontier_subset_closure hp_fr
  -- 0. Finite cut-time cap `ρ₁` strictly above both `R` and `max_{y ∈ closure Ω} d(p, y)`
  have hdist_fin (y : M) : riemannianEDistOf g p y ≠ ⊤ := by
    let := intrinsicSurfaceMetric g
    rw [← intrinsicSurfaceMetric_edist g p y]
    exact edist_ne_top p y
  have hdist_real_cont : Continuous fun y : M => (riemannianEDistOf g p y).toReal :=
    continuous_iff_continuousAt.mpr fun y =>
      (ENNReal.continuousAt_toReal (hdist_fin y)).comp
        (f := fun z : M => riemannianEDistOf g p z) (disk_cut_free_dist_continuous g p).continuousAt
  obtain ⟨y_max, -, hy_max⟩ := compactΩ.exists_isMaxOn ⟨p, hp_cl⟩ hdist_real_cont.continuousOn
  set D : ℝ := (riemannianEDistOf g p y_max).toReal with hD_def
  set ρ₁ : ℝ := max D R + 1 with hρ₁_def
  have hRρ₁ : R < ρ₁ := lt_of_le_of_lt (le_max_right D R) (by linarith)
  have hρxρ₁ : ρx < ρ₁ := hρxR.trans hRρ₁
  have hρ₁_pos : 0 < ρ₁ := hρx.trans hρxρ₁
  have hD_bound : ∀ y ∈ closure Ω, riemannianEDistOf g p y < ENNReal.ofReal ρ₁ := by
    intro y hy
    rw [← ENNReal.ofReal_toReal (hdist_fin y)]
    exact (ENNReal.ofReal_lt_ofReal_iff hρ₁_pos).mpr
      ((hy_max hy).trans_lt (lt_of_le_of_lt (le_max_left D R) (by linarith)))
  -- 1. Cut time `τ θ` capped at `ρ₁`
  set S : ℝ → Set ℝ := fun θ =>
    {t : ℝ | t ∈ Icc (0:ℝ) ρ₁ ∧ normalFrame g p (t • diskCutFreeDir θ) ∈ expDomain g p ∧
      DiskCutFreeMinimizing g p (t • diskCutFreeDir θ)} with hS_def
  set τ : ℝ → ℝ := diskCutFreeLocalCutTime g p ρ₁ with hτ_def
  have hS_zero (θ : ℝ) : (0:ℝ) ∈ S θ :=
    ⟨⟨le_rfl, hρ₁_pos.le⟩, by rw [zero_smul, map_zero]; exact zero_mem_expDomain g p,
      by rw [zero_smul]; exact disk_cut_free_min_zero g p⟩
  have hS_ne (θ : ℝ) : (S θ).Nonempty := ⟨0, hS_zero θ⟩
  have hS_bdd (θ : ℝ) : BddAbove (S θ) := ⟨ρ₁, fun t ht => ht.1.2⟩
  have hτ_le (θ : ℝ) : τ θ ≤ ρ₁ := csSup_le (hS_ne θ) fun t ht => ht.1.2
  -- positivity of `τ θ`
  obtain ⟨ε₀, ε₀pos, ε₀R, -, hsmall⟩ := disk_cut_free_small_min g p compact nonpositive hR_pos
  have τpos (θ : ℝ) : 0 < τ θ := by
    set t₀ : ℝ := min (ε₀ / 2) ρ₁
    have ht₀_pos : 0 < t₀ := lt_min (by linarith) hρ₁_pos
    have ht₀_ball : t₀ • diskCutFreeDir θ ∈ ball (0:ℂ) ε₀ := by
      rw [mem_ball_zero_iff, disk_cut_free_smul_dir_norm ht₀_pos.le]
      exact (min_le_left _ _).trans_lt (by linarith)
    have ht₀_S : t₀ ∈ S θ :=
      ⟨⟨ht₀_pos.le, min_le_right _ _⟩,
        disk_cut_free_domain g p compact (ball_subset_ball ε₀R ht₀_ball),
        hsmall _ ht₀_ball⟩
    exact ht₀_pos.trans_le (le_csSup (hS_bdd θ) ht₀_S)
  -- strictly below `τ θ`, the ray lies in `expDomain g p` and minimizes
  have hbelow (θ : ℝ) {t : ℝ} (ht : t ∈ Ico (0:ℝ) (τ θ)) :
      normalFrame g p (t • diskCutFreeDir θ) ∈ expDomain g p ∧
        DiskCutFreeMinimizing g p (t • diskCutFreeDir θ) := by
    obtain ⟨t', ht'S, htt'⟩ := exists_lt_of_lt_csSup (hS_ne θ) ht.2
    have ht'_pos : 0 < t' := ht.1.trans_lt htt'
    have hfrac : t / t' ∈ Icc (0:ℝ) 1 := ⟨div_nonneg ht.1 ht'_pos.le, (div_le_one ht'_pos).mpr htt'.le⟩
    have hdom := disk_cut_free_local_smul_mem g p ht'S.2.1 hfrac
    have hmin := disk_cut_free_local_min_smul g p ht'S.2.1 ht'S.2.2 hfrac
    rw [smul_smul, div_mul_cancel₀ t ht'_pos.ne'] at hdom hmin
    exact ⟨hdom, hmin⟩
  -- exact values at `α` and `β`
  have τα : τ α = ρx := by
    apply le_antisymm
    · refine csSup_le (hS_ne α) fun t ht => ?_
      by_contra big
      rw [not_le] at big
      have key := disk_cut_free_local_not_min_of_gt g p nonpositive ha_dom hb_dom hab meet
        minα minβ (t := t / ρx) ((one_lt_div hρx).mpr big) (by
          rw [ha_def, smul_smul, div_mul_cancel₀ t hρx.ne']; exact ht.2.1)
      rw [ha_def, smul_smul, div_mul_cancel₀ t hρx.ne'] at key
      exact key ht.2.2
    · exact le_csSup (hS_bdd α) ⟨⟨hρx.le, hρxρ₁.le⟩, ha_dom, minα⟩
  have τβ : τ β = ρx := by
    apply le_antisymm
    · refine csSup_le (hS_ne β) fun t ht => ?_
      by_contra big
      rw [not_le] at big
      have key := disk_cut_free_local_not_min_of_gt g p nonpositive hb_dom ha_dom hab.symm
        meet.symm minβ minα (t := t / ρx) ((one_lt_div hρx).mpr big) (by
          rw [hb_def, smul_smul, div_mul_cancel₀ t hρx.ne']; exact ht.2.1)
      rw [hb_def, smul_smul, div_mul_cancel₀ t hρx.ne'] at key
      exact key ht.2.2
    · exact le_csSup (hS_bdd β) ⟨⟨hρx.le, hρxρ₁.le⟩, hb_dom, minβ⟩
  -- open sector rays avoid `frontier Ω` before `τ θ`
  have avoid : ∀ θ ∈ Ioo α β, ∀ t ∈ Ioo (0:ℝ) (τ θ),
      framedExpMap g p (t • diskCutFreeDir θ) ∉ frontier Ω := by
    intro θ hθ t ht hfr
    obtain ⟨hu_dom, minu⟩ := hbelow θ ⟨ht.1.le, ht.2⟩
    obtain ⟨t', ht'S, htt'⟩ := exists_lt_of_lt_csSup (hS_ne θ) ht.2
    have stop (u' : ℂ) (hu'_dom : normalFrame g p u' ∈ expDomain g p)
        (ne : t • diskCutFreeDir θ ≠ u')
        (same : framedExpMap g p (t • diskCutFreeDir θ) = framedExpMap g p u')
        (minu' : DiskCutFreeMinimizing g p u') : False := by
      have key := disk_cut_free_local_not_min_of_gt g p nonpositive hu_dom hu'_dom ne same minu
        minu' (t := t' / t) ((one_lt_div ht.1).mpr htt') (by
          rw [smul_smul, div_mul_cancel₀ t' ht.1.ne']; exact ht'S.2.1)
      rw [smul_smul, div_mul_cancel₀ t' ht.1.ne'] at key
      exact key ht'S.2.2
    obtain ⟨σ, hσ, h | h⟩ := edge _ hfr
    · have mdom := disk_cut_free_local_smul_mem g p ha_dom hσ
      have mmin := disk_cut_free_local_min_smul g p ha_dom minα hσ
      refine stop _ mdom (fun e => ?_) h mmin
      have norms := disk_cut_free_min_norm_eq g p h minu mmin
      rw [disk_cut_free_smul_dir_norm ht.1.le, smul_smul,
        disk_cut_free_smul_dir_norm (mul_nonneg hσ.1 hρx.le)] at norms
      rw [smul_smul, ← norms] at e
      have := disk_cut_free_smul_dir_inj ht.1 (by
        rw [abs_of_pos (sub_pos.mpr hθ.1)]; linarith [hθ.2]) e
      exact hθ.1.ne' this
    · have mdom := disk_cut_free_local_smul_mem g p hb_dom hσ
      have mmin := disk_cut_free_local_min_smul g p hb_dom minβ hσ
      refine stop _ mdom (fun e => ?_) h mmin
      have norms := disk_cut_free_min_norm_eq g p h minu mmin
      rw [disk_cut_free_smul_dir_norm ht.1.le, smul_smul,
        disk_cut_free_smul_dir_norm (mul_nonneg hσ.1 hρx.le)] at norms
      rw [smul_smul, ← norms] at e
      have := disk_cut_free_smul_dir_inj ht.1 (by
        rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hθ.2)]; linarith [hθ.1]) e
      exact hθ.2.ne this
  -- open sector rays stay inside `Ω` before `τ θ`
  obtain ⟨ε, εpos, hsector⟩ := sector
  have segment : ∀ θ ∈ Ioo α β, ∀ t ∈ Ioo (0:ℝ) (τ θ),
      framedExpMap g p (t • diskCutFreeDir θ) ∈ Ω := by
    intro θ hθ t ht
    by_contra notIn
    set t₀ : ℝ := min (ε / 2) (t / 2) with ht₀
    have t₀pos : 0 < t₀ := lt_min (by linarith) (by linarith [ht.1])
    have t₀t : t₀ < t := (min_le_right _ _).trans_lt (by linarith [ht.1])
    have inΩ : framedExpMap g p (t₀ • diskCutFreeDir θ) ∈ Ω :=
      hsector θ hθ t₀ ⟨t₀pos, (min_le_left _ _).trans_lt (by linarith)⟩
    have cont : ContinuousOn (fun σ : ℝ => framedExpMap g p (σ • diskCutFreeDir θ)) (Icc t₀ t) := by
      intro σ hσ
      have hdom := (hbelow θ ⟨t₀pos.le.trans hσ.1, hσ.2.trans_lt ht.2⟩).1
      exact ((disk_cut_free_local_continuousAt g p hdom).comp
        (f := fun σ : ℝ => σ • diskCutFreeDir θ)
        (continuous_id.smul continuous_const).continuousAt).continuousWithinAt
    by_cases fr : framedExpMap g p (t • diskCutFreeDir θ) ∈ frontier Ω
    · exact avoid θ hθ t ht fr
    · have outside : framedExpMap g p (t • diskCutFreeDir θ) ∉ closure Ω := by
        intro hc
        exact fr ⟨hc, by rw [openΩ.interior_eq]; exact notIn⟩
      obtain ⟨σ, hσ, hσfr⟩ := disk_cut_free_meets_frontier openΩ cont
        ⟨le_rfl, t₀t.le⟩ ⟨t₀t.le, le_rfl⟩ inΩ outside
      exact avoid θ hθ σ ⟨t₀pos.trans_le hσ.1, hσ.2.trans_lt ht.2⟩ hσfr
  -- compactness continuation yields `τ θ • dir θ ∈ expDomain g p`, `ψ θ ∈ closure Ω`,
  -- `DiskCutFreeMinimizing`, and `τ θ < ρ₁` on all of `Icc α β`
  set ψ : ℝ → M := fun θ => framedExpMap g p (τ θ • diskCutFreeDir θ) with hψ_def
  have qDom : ∀ θ ∈ Icc α β, normalFrame g p (τ θ • diskCutFreeDir θ) ∈ expDomain g p := by
    intro θ hθ
    rcases eq_or_lt_of_le hθ.1 with rfl | lt₁
    · rw [τα]; exact ha_dom
    rcases eq_or_lt_of_le hθ.2 with rfl | lt₂
    · rw [τβ]; exact hb_dom
    refine disk_cut_free_local_mem_expDomain_of_compact g p compactΩ
      (normalFrame g p (τ θ • diskCutFreeDir θ)) ?_
    intro s hs _
    have hseg := segment θ ⟨lt₁, lt₂⟩ (s * τ θ)
      ⟨mul_pos hs.1 (τpos θ), (mul_lt_iff_lt_one_left (τpos θ)).mpr hs.2⟩
    have hpt : expMap g p (s • normalFrame g p (τ θ • diskCutFreeDir θ)) =
        framedExpMap g p ((s * τ θ) • diskCutFreeDir θ) := by
      rw [framedExpMap_apply, ← map_smul, smul_smul]
    rw [hpt]
    exact subset_closure hseg
  have minτ : ∀ θ ∈ Icc α β, DiskCutFreeMinimizing g p (τ θ • diskCutFreeDir θ) := by
    intro θ hθ
    have lineLim : Tendsto (fun t : ℝ => t • diskCutFreeDir θ) (𝓝[<] (τ θ))
        (𝓝 (τ θ • diskCutFreeDir θ)) :=
      ((continuous_id.smul continuous_const).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    refine disk_cut_free_local_min_of_tendsto g p (qDom θ hθ) lineLim ?_
    filter_upwards [Ioo_mem_nhdsLT (τpos θ)] with t ht
    exact (hbelow θ ⟨ht.1.le, ht.2⟩).2
  have ψInCl : ∀ θ ∈ Icc α β, ψ θ ∈ closure Ω := by
    intro θ hθ
    rcases eq_or_lt_of_le hθ.1 with rfl | lt₁
    · simp only [hψ_def, τα]
      have h := (front_mem 1 ⟨zero_le_one, le_rfl⟩).1
      rw [one_smul] at h
      exact frontier_subset_closure h
    rcases eq_or_lt_of_le hθ.2 with rfl | lt₂
    · simp only [hψ_def, τβ]
      have h := (front_mem 1 ⟨zero_le_one, le_rfl⟩).2
      rw [one_smul] at h
      exact frontier_subset_closure h
    have contAt : ContinuousAt (fun t : ℝ => framedExpMap g p (t • diskCutFreeDir θ)) (τ θ) :=
      (disk_cut_free_local_continuousAt g p (qDom θ hθ)).comp
        (f := fun t : ℝ => t • diskCutFreeDir θ) (continuous_id.smul continuous_const).continuousAt
    refine mem_closure_of_tendsto (contAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (τ θ)))) ?_
    filter_upwards [Ioo_mem_nhdsLT (τpos θ)] with t ht
    exact segment θ ⟨lt₁, lt₂⟩ t ht
  have segInCl : ∀ θ ∈ Icc α β, ∀ s ∈ Icc (0:ℝ) 1,
      framedExpMap g p (s • (τ θ • diskCutFreeDir θ)) ∈ closure Ω := by
    intro θ hθ s hs
    rcases eq_or_lt_of_le hθ.1 with rfl | lt₁
    · rw [τα]; exact frontier_subset_closure (front_mem s hs).1
    rcases eq_or_lt_of_le hθ.2 with rfl | lt₂
    · rw [τβ]; exact frontier_subset_closure (front_mem s hs).2
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · rw [zero_smul, disk_cut_free_exp_zero]; exact hp_cl
    rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
    · rw [one_smul]; exact ψInCl θ hθ
    · rw [smul_smul]
      exact subset_closure (segment θ ⟨lt₁, lt₂⟩ (s * τ θ)
        ⟨mul_pos hs_pos (τpos θ), (mul_lt_iff_lt_one_left (τpos θ)).mpr hs_lt⟩)
  have cutBound : ∀ θ ∈ Icc α β, τ θ < ρ₁ := by
    intro θ hθ
    have d := hD_bound _ (ψInCl θ hθ)
    have m := minτ θ hθ
    unfold DiskCutFreeMinimizing at m
    change riemannianEDistOf g p (framedExpMap g p (τ θ • diskCutFreeDir θ)) < _ at d
    rw [m, disk_cut_free_smul_dir_norm (τpos θ).le] at d
    exact (ENNReal.ofReal_lt_ofReal_iff'.mp d).1
  have notMinAfter (θ : ℝ) {t : ℝ} (ht : τ θ < t) (htρ : t ≤ ρ₁)
      (ht_dom : normalFrame g p (t • diskCutFreeDir θ) ∈ expDomain g p) :
      ¬ DiskCutFreeMinimizing g p (t • diskCutFreeDir θ) := by
    intro hmin
    have hle := le_csSup (hS_bdd θ) ⟨⟨(τpos θ).le.trans ht.le, htρ⟩, ht_dom, hmin⟩
    exact not_le.mpr ht hle
  -- 2. Every cut point `ψ θ` (`θ ∈ [α, β]`) has a second minimizing preimage staying in `closure Ω`
  have secondPreimage : ∀ θ ∈ Icc α β, ∃ w : ℂ,
      normalFrame g p w ∈ expDomain g p ∧ w ≠ τ θ • diskCutFreeDir θ ∧
      framedExpMap g p w = ψ θ ∧ DiskCutFreeMinimizing g p w ∧
      ∀ s ∈ Icc (0:ℝ) 1, framedExpMap g p (s • w) ∈ closure Ω := by
    intro θ hθ
    rcases eq_or_lt_of_le hθ.1 with rfl | lt₁
    · refine ⟨b, hb_dom, by rw [τα]; exact hab.symm, by simp only [hψ_def, τα]; exact meet.symm,
        minβ, fun s hs => frontier_subset_closure (front_mem s hs).2⟩
    rcases eq_or_lt_of_le hθ.2 with rfl | lt₂
    · refine ⟨a, ha_dom, by rw [τβ]; exact hab, by simp only [hψ_def, τβ]; exact meet,
        minα, fun s hs => frontier_subset_closure (front_mem s hs).1⟩
    by_cases hψΩ : ψ θ ∈ Ω
    · -- `ψ θ ∈ Ω` (open): push past `τ θ` inside `Ω` and run backwards Hopf–Rinow in `closure Ω`
      set z : ℂ := τ θ • diskCutFreeDir θ with hz_def
      have hz_dom : normalFrame g p z ∈ expDomain g p := qDom θ hθ
      have hlineCont : Continuous fun t : ℝ => t • z := continuous_id.smul continuous_const
      have hnear_dom : ∀ᶠ t in 𝓝 (1:ℝ), normalFrame g p (t • z) ∈ expDomain g p :=
        hlineCont.continuousAt.preimage_mem_nhds
          (t := {u : ℂ | normalFrame g p u ∈ expDomain g p})
          (by rw [one_smul]; exact (disk_cut_free_local_expDomain_isOpen g p).mem_nhds hz_dom)
      have hnear_Ω : ∀ᶠ t in 𝓝 (1:ℝ), framedExpMap g p (t • z) ∈ Ω := by
        have hcont : ContinuousAt (fun t : ℝ => framedExpMap g p (t • z)) 1 :=
          (disk_cut_free_local_continuousAt g p (by rw [one_smul]; exact hz_dom)).comp
            (f := fun t : ℝ => t • z) hlineCont.continuousAt
        exact hcont.preimage_mem_nhds (by
          show Ω ∈ 𝓝 (framedExpMap g p ((1:ℝ) • z))
          rw [one_smul]; exact openΩ.mem_nhds hψΩ)
      have hnear_ρ₁ : ∀ᶠ t in 𝓝 (1:ℝ), t * τ θ < ρ₁ := by
        have h : Tendsto (fun t : ℝ => t * τ θ) (𝓝 1) (𝓝 (1 * τ θ)) :=
          (continuous_id.mul continuous_const).tendsto 1
        rw [one_mul] at h
        exact h.eventually (gt_mem_nhds (cutBound θ hθ))
      have hall : ∀ᶠ t in 𝓝 (1:ℝ),
          normalFrame g p (t • z) ∈ expDomain g p ∧
            framedExpMap g p (t • z) ∈ Ω ∧ t * τ θ < ρ₁ :=
        hnear_dom.and (hnear_Ω.and hnear_ρ₁)
      obtain ⟨δ, δpos, hδ⟩ := Metric.mem_nhds_iff.mp hall
      set ts : ℕ → ℝ := fun n => 1 + δ / ((n:ℝ) + 2) with hts_def
      have hts_gt (n : ℕ) : 1 < ts n := by
        have : 0 < δ / ((n:ℝ) + 2) := div_pos δpos (by positivity)
        simp only [hts_def]; linarith
      have hts_ball (n : ℕ) : ts n ∈ ball (1:ℝ) δ := by
        rw [mem_ball, Real.dist_eq]
        have pos : 0 < δ / ((n:ℝ) + 2) := div_pos δpos (by positivity)
        have lt : δ / ((n:ℝ) + 2) < δ := div_lt_self δpos (by linarith [n.cast_nonneg (α := ℝ)])
        simp only [hts_def, add_sub_cancel_left, abs_of_pos pos]
        exact lt
      have hprop (n : ℕ) := hδ (hts_ball n)
      have hts_lim : Tendsto ts atTop (𝓝 1) := by
        have h0 : Tendsto (fun n : ℕ => δ / ((n:ℝ) + 2)) atTop (𝓝 0) := by
          have h := tendsto_const_div_atTop_nhds_zero_nat δ
          have shift := (tendsto_add_atTop_iff_nat 2).mpr h
          refine shift.congr fun n => ?_
          push_cast; ring
        simpa [hts_def] using (tendsto_const_nhds (x := (1:ℝ))).add h0
      have hnotmin (n : ℕ) : ¬ DiskCutFreeMinimizing g p (ts n • z) := by
        rw [hz_def, smul_smul]
        exact notMinAfter θ (by nlinarith [hts_gt n, τpos θ]) (hprop n).2.2.le
          (by rw [← smul_smul]; exact (hprop n).1)
      have htnorm (n : ℕ) : ‖ts n • z‖ = ts n * τ θ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans (hts_gt n)),
          hz_def, disk_cut_free_smul_dir_norm (τpos θ).le]
      have hstrict (n : ℕ) : riemannianEDistOf g p (framedExpMap g p (ts n • z)) <
          ENNReal.ofReal (ts n * τ θ) := by
        rw [← htnorm n]
        exact lt_of_le_of_ne (disk_cut_free_local_dist_le g p (hprop n).1) (hnotmin n)
      choose ws hws_dom hws_eq hws_min hws_cl using fun n =>
        disk_cut_free_local_exists_min_in_closure g p nonpositive ha_dom hb_dom hab meet minα minβ
          openΩ compactΩ edge front_mem (subset_closure (hprop n).2.1)
      have hws_norm (n : ℕ) : ‖ws n‖ < ts n * τ θ := by
        have h := hws_min n
        unfold DiskCutFreeMinimizing at h
        have s := hstrict n
        rw [← hws_eq n, h] at s
        exact (ENNReal.ofReal_lt_ofReal_iff'.mp s).1
      have hws_ball (n : ℕ) : ws n ∈ closedBall (0:ℂ) ρ₁ := by
        rw [mem_closedBall_zero_iff]
        exact (hws_norm n).le.trans (hprop n).2.2.le
      obtain ⟨w₀, -, φ, mono, hlim_w⟩ :=
        (isCompact_closedBall (0:ℂ) ρ₁).tendsto_subseq hws_ball
      obtain ⟨hw₀_dom, hw₀_cl⟩ := disk_cut_free_local_mem_expDomain_of_tendsto_in_compact g p
        compactΩ hlim_w (fun n s hs => hws_cl (φ n) s hs)
      have htsφ : Tendsto (ts ∘ φ) atTop (𝓝 1) := hts_lim.comp mono.tendsto_atTop
      have hlineLim : Tendsto (fun n => ts (φ n) • z) atTop (𝓝 z) := by
        have h := (hlineCont.tendsto 1).comp htsφ
        rwa [one_smul] at h
      have himg1 : Tendsto (fun n => framedExpMap g p (ws (φ n))) atTop
          (𝓝 (framedExpMap g p w₀)) :=
        (disk_cut_free_local_continuousAt g p hw₀_dom).tendsto.comp hlim_w
      have himg2 : Tendsto (fun n => framedExpMap g p (ws (φ n))) atTop (𝓝 (ψ θ)) := by
        have h := (disk_cut_free_local_continuousAt g p hz_dom).tendsto.comp hlineLim
        exact h.congr fun n => (hws_eq (φ n)).symm
      have hsame : framedExpMap g p w₀ = ψ θ := tendsto_nhds_unique himg1 himg2
      have hminw₀ : DiskCutFreeMinimizing g p w₀ :=
        disk_cut_free_local_min_of_tendsto g p hw₀_dom hlim_w
          (Eventually.of_forall fun n => hws_min (φ n))
      refine ⟨w₀, hw₀_dom, ?_, hsame, hminw₀, hw₀_cl⟩
      intro heq
      rw [heq] at hlim_w
      obtain ⟨U, hU, hinj⟩ := disk_cut_free_local_locally_injective g p nonpositive hz_dom
      obtain ⟨n, hn1, hn2⟩ := ((hlim_w.eventually hU).and (hlineLim.eventually hU)).exists
      have hsame_n := hinj hn1 hn2 (hws_eq (φ n))
      have hnorm_eq := congrArg norm hsame_n
      rw [htnorm (φ n)] at hnorm_eq
      exact (hws_norm (φ n)).ne hnorm_eq
    · -- `ψ θ ∈ frontier Ω`: the second preimage lies directly on `γ_α` or `γ_β`
      have hψ_fr : ψ θ ∈ frontier Ω := ⟨ψInCl θ hθ, by rw [openΩ.interior_eq]; exact hψΩ⟩
      obtain ⟨σ, hσ, hca | hcb⟩ := edge (ψ θ) hψ_fr
      · have hdom := disk_cut_free_local_smul_mem g p ha_dom hσ
        have hmin := disk_cut_free_local_min_smul g p ha_dom minα hσ
        refine ⟨σ • a, hdom, ?_, hca.symm, hmin, fun s hs => ?_⟩
        · intro heq
          have norms := disk_cut_free_min_norm_eq g p hca.symm hmin (minτ θ hθ)
          rw [ha_def, smul_smul, disk_cut_free_smul_dir_norm (mul_nonneg hσ.1 hρx.le),
            disk_cut_free_smul_dir_norm (τpos θ).le] at norms
          rw [ha_def, smul_smul, norms] at heq
          have := disk_cut_free_smul_dir_inj (τpos θ) (by
            rw [abs_sub_comm, abs_of_pos (sub_pos.mpr lt₁)]; linarith [lt₂]) heq
          exact lt₁.ne this
        · rw [smul_smul]
          exact frontier_subset_closure (front_mem (s * σ)
            ⟨mul_nonneg hs.1 hσ.1, by nlinarith [hs.1, hs.2, hσ.1, hσ.2]⟩).1
      · have hdom := disk_cut_free_local_smul_mem g p hb_dom hσ
        have hmin := disk_cut_free_local_min_smul g p hb_dom minβ hσ
        refine ⟨σ • b, hdom, ?_, hcb.symm, hmin, fun s hs => ?_⟩
        · intro heq
          have norms := disk_cut_free_min_norm_eq g p hcb.symm hmin (minτ θ hθ)
          rw [hb_def, smul_smul, disk_cut_free_smul_dir_norm (mul_nonneg hσ.1 hρx.le),
            disk_cut_free_smul_dir_norm (τpos θ).le] at norms
          rw [hb_def, smul_smul, norms] at heq
          have := disk_cut_free_smul_dir_inj (τpos θ) (by
            rw [abs_of_pos (sub_pos.mpr lt₂)]; linarith [lt₁]) heq
          exact lt₂.ne' this
        · rw [smul_smul]
          exact frontier_subset_closure (front_mem (s * σ)
            ⟨mul_nonneg hs.1 hσ.1, by nlinarith [hs.1, hs.2, hσ.1, hσ.2]⟩).2
  -- 3. `τ` is continuous on `Icc α β`
  have τContOn : ContinuousOn τ (Icc α β) := by
    rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
    intro xs x₀ lim
    have hθs_lim : Tendsto (fun n => (xs n : ℝ)) atTop (𝓝 (x₀ : ℝ)) :=
      continuous_subtype_val.continuousAt.tendsto.comp lim
    set θ₀ : ℝ := x₀.1 with hθ₀_def
    have hθ₀ : θ₀ ∈ Icc α β := x₀.2
    have pointCont : Continuous fun q : ℝ × ℝ => q.1 • diskCutFreeDir q.2 :=
      continuous_fst.smul (disk_cut_free_dir_continuous.comp continuous_snd)
    apply tendsto_of_subseq_tendsto
    intro ns hns
    set θ' : ℕ → ℝ := fun n => (xs (ns n) : ℝ) with hθ'_def
    have hθ'_mem (n : ℕ) : θ' n ∈ Icc α β := (xs (ns n)).2
    have hθ'_lim : Tendsto θ' atTop (𝓝 θ₀) := hθs_lim.comp hns
    choose w hw_dom hw_ne hw_eq hw_min hw_cl using fun n => secondPreimage (θ' n) (hθ'_mem n)
    have hwnorm (n : ℕ) : ‖w n‖ = τ (θ' n) := by
      have h := disk_cut_free_min_norm_eq g p (hw_eq n) (hw_min n) (minτ (θ' n) (hθ'_mem n))
      rwa [disk_cut_free_smul_dir_norm (τpos (θ' n)).le] at h
    have hinCompact (n : ℕ) : (τ (θ' n), w n) ∈ Icc (0:ℝ) ρ₁ ×ˢ closedBall (0:ℂ) ρ₁ :=
      ⟨⟨(τpos (θ' n)).le, hτ_le (θ' n)⟩,
        mem_closedBall_zero_iff.mpr ((hwnorm n).le.trans (hτ_le (θ' n)))⟩
    obtain ⟨⟨T, w₀⟩, hTw, φ, mono, conv⟩ :=
      (isCompact_Icc.prod (isCompact_closedBall (0:ℂ) ρ₁)).tendsto_subseq hinCompact
    refine ⟨φ, ?_⟩
    have convT : Tendsto (fun n => τ (θ' (φ n))) atTop (𝓝 T) :=
      (continuous_fst.tendsto _).comp conv
    have convW : Tendsto (fun n => w (φ n)) atTop (𝓝 w₀) :=
      (continuous_snd.tendsto _).comp conv
    have hθφ : Tendsto (fun n => θ' (φ n)) atTop (𝓝 θ₀) := hθ'_lim.comp mono.tendsto_atTop
    have hpts : Tendsto (fun n => τ (θ' (φ n)) • diskCutFreeDir (θ' (φ n))) atTop
        (𝓝 (T • diskCutFreeDir θ₀)) :=
      (pointCont.tendsto (T, θ₀)).comp (convT.prodMk_nhds hθφ)
    obtain ⟨hT_dom, -⟩ := disk_cut_free_local_mem_expDomain_of_tendsto_in_compact g p compactΩ
      hpts (fun n s hs => segInCl (θ' (φ n)) (hθ'_mem (φ n)) s hs)
    obtain ⟨hw₀_dom, -⟩ := disk_cut_free_local_mem_expDomain_of_tendsto_in_compact g p compactΩ
      convW (fun n s hs => hw_cl (φ n) s hs)
    have hminT : DiskCutFreeMinimizing g p (T • diskCutFreeDir θ₀) :=
      disk_cut_free_local_min_of_tendsto g p hT_dom hpts
        (Eventually.of_forall fun n => minτ (θ' (φ n)) (hθ'_mem (φ n)))
    have Tle : T ≤ τ θ₀ := le_csSup (hS_bdd θ₀) ⟨hTw.1, hT_dom, hminT⟩
    have Tge : τ θ₀ ≤ T := by
      by_contra small
      rw [not_le] at small
      have hw₀_norm : ‖w₀‖ = T :=
        tendsto_nhds_unique ((continuous_norm.tendsto _).comp convW)
          (convT.congr fun n => (hwnorm (φ n)).symm)
      have hsameE : framedExpMap g p w₀ = framedExpMap g p (T • diskCutFreeDir θ₀) := by
        have l1 := (disk_cut_free_local_continuousAt g p hw₀_dom).tendsto.comp convW
        have l2 := (disk_cut_free_local_continuousAt g p hT_dom).tendsto.comp hpts
        exact tendsto_nhds_unique l1 (l2.congr fun n => (hw_eq (φ n)).symm)
      have hminw₀ : DiskCutFreeMinimizing g p w₀ :=
        disk_cut_free_local_min_of_tendsto g p hw₀_dom convW
          (Eventually.of_forall fun n => hw_min (φ n))
      by_cases heq : w₀ = T • diskCutFreeDir θ₀
      · obtain ⟨U, hU, hinj⟩ := disk_cut_free_local_locally_injective g p nonpositive hT_dom
        rw [heq] at convW
        obtain ⟨n, h1, h2⟩ := ((convW.eventually hU).and (hpts.eventually hU)).exists
        exact hw_ne (φ n) (hinj h1 h2 (hw_eq (φ n)))
      · have Tpos : 0 < T := by
          by_contra nonpos
          have zero : T = 0 := le_antisymm (not_lt.mp nonpos) hTw.1.1
          apply heq
          rw [zero, zero_smul]
          exact norm_eq_zero.mp (hw₀_norm.trans zero)
        have key := disk_cut_free_local_not_min_of_gt g p nonpositive hT_dom hw₀_dom
          (Ne.symm heq) hsameE.symm hminT hminw₀ (t := τ θ₀ / T) ((one_lt_div Tpos).mpr small)
          (by rw [smul_smul, div_mul_cancel₀ _ Tpos.ne']; exact qDom θ₀ hθ₀)
        rw [smul_smul, div_mul_cancel₀ _ Tpos.ne'] at key
        exact key (minτ θ₀ hθ₀)
    have Teq : T = τ θ₀ := le_antisymm Tle Tge
    change Tendsto (fun n => τ (θ' (φ n))) atTop (𝓝 (τ θ₀))
    rw [← Teq]
    exact convT
  -- 4. The cut curve `ψ` on `Icc α β` is continuous, locally injective, and closes up
  set q : ℝ → ℂ := fun θ => τ θ • diskCutFreeDir θ with hq_def
  have qContOn : ContinuousOn q (Icc α β) :=
    τContOn.smul disk_cut_free_dir_continuous.continuousOn
  have ψContOn : ContinuousOn ψ (Icc α β) := fun θ hθ =>
    (disk_cut_free_local_continuousAt g p (qDom θ hθ)).comp_continuousWithinAt (f := q) (qContOn θ hθ)
  have qInj : InjOn q (Icc α β) := by
    intro θ hθ θ' hθ' same
    have norms := congrArg norm same
    simp only [hq_def] at norms same
    rw [disk_cut_free_smul_dir_norm (τpos θ).le, disk_cut_free_smul_dir_norm (τpos θ').le] at norms
    rw [norms] at same
    refine disk_cut_free_smul_dir_inj (τpos θ') ?_ same
    rw [abs_lt]
    constructor <;> linarith [hθ.1, hθ.2, hθ'.1, hθ'.2]
  have localInj : ∀ θ₀ ∈ Icc α β, ∃ δ > 0, InjOn ψ (Icc α β ∩ ball θ₀ δ) := by
    intro θ₀ hθ₀
    obtain ⟨U, hU, hinj⟩ := disk_cut_free_local_locally_injective g p nonpositive (qDom θ₀ hθ₀)
    have hpre : q ⁻¹' U ∈ 𝓝[Icc α β] θ₀ := (qContOn θ₀ hθ₀).preimage_mem_nhdsWithin hU
    obtain ⟨δ, δpos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp hpre
    refine ⟨δ, δpos, fun θ hθ θ' hθ' same =>
      qInj hθ.1 hθ'.1 (hinj (hδ ⟨hθ.2, hθ.1⟩) (hδ ⟨hθ'.2, hθ'.1⟩) same)⟩
  have closes : ψ α = ψ β := by
    simp only [hψ_def, τα, τβ]
    exact meet
  obtain ⟨s, t, hαs, hst, htβ, hψst, hinj⟩ :=
    disk_cut_free_simple_subloop hαβ ψContOn localInj closes
  have stαβ : Icc s t ⊆ Icc α β := Icc_subset_Icc hαs htβ
  have loopIn : ψ '' Icc s t ⊆ closure Ω := by
    rintro _ ⟨θ, hθ, rfl⟩
    exact ψInCl θ (stαβ hθ)
  obtain ⟨Ω', openΩ', neΩ', subΩ', frontΩ', pNotIn⟩ :=
    jordan ψ s t hst (ψContOn.mono stαβ) hinj hψst loopIn
  -- 5. No point of `frontier Ω' ⊆ ψ '' Icc s t` is an interior point of a minimizing segment
  have notInterior : ∀ y ∈ frontier Ω', ∀ v : ℂ, normalFrame g p v ∈ expDomain g p →
      DiskCutFreeMinimizing g p v → ∀ σ ∈ Ioo (0:ℝ) 1, framedExpMap g p (σ • v) ≠ y := by
    intro y hy v hv minv σ hσ same
    obtain ⟨θ, hθ, rfl⟩ := frontΩ' hy
    have hθ' : θ ∈ Icc α β := stαβ hθ
    have hsv_dom := disk_cut_free_local_smul_mem g p hv ⟨hσ.1.le, hσ.2.le⟩
    have minsv := disk_cut_free_local_min_smul g p hv minv ⟨hσ.1.le, hσ.2.le⟩
    by_cases eq : σ • v = τ θ • diskCutFreeDir θ
    · have veq : v = (τ θ / σ) • diskCutFreeDir θ := by
        calc v = σ⁻¹ • (σ • v) := by rw [smul_smul, inv_mul_cancel₀ hσ.1.ne', one_smul]
          _ = σ⁻¹ • (τ θ • diskCutFreeDir θ) := by rw [eq]
          _ = (τ θ / σ) • diskCutFreeDir θ := by rw [smul_smul, div_eq_inv_mul]
      have bigger : τ θ < τ θ / σ := by
        rw [lt_div_iff₀ hσ.1]; nlinarith [hσ.2, τpos θ]
      set t' : ℝ := min (τ θ / σ) ρ₁
      have t'ρ₁ : t' ≤ ρ₁ := min_le_right _ _
      have τt' : τ θ < t' := lt_min bigger (cutBound θ hθ')
      have tpos : 0 < τ θ / σ := (τpos θ).trans bigger
      have hunit : t' / (τ θ / σ) ∈ Icc (0:ℝ) 1 :=
        ⟨div_nonneg ((τpos θ).trans τt').le tpos.le, (div_le_one tpos).mpr (min_le_left _ _)⟩
      have hdom' := disk_cut_free_local_smul_mem g p hv hunit
      have hmin' := disk_cut_free_local_min_smul g p hv minv hunit
      rw [veq, smul_smul, div_mul_cancel₀ t' tpos.ne'] at hdom' hmin'
      exact notMinAfter θ τt' t'ρ₁ hdom' hmin'
    · have key := disk_cut_free_local_not_min_of_gt g p nonpositive hsv_dom (qDom θ hθ') eq same
        minsv (minτ θ hθ') (t := 1 / σ) ((one_lt_div hσ.1).mpr hσ.2) (by
          rw [smul_smul, one_div, inv_mul_cancel₀ hσ.1.ne', one_smul]; exact hv)
      rw [smul_smul, one_div, inv_mul_cancel₀ hσ.1.ne', one_smul] at key
      exact key minv
  have pNotFr : p ∉ frontier Ω' := by
    intro hp
    obtain ⟨θ, hθ, hψθ⟩ := frontΩ' hp
    have m := minτ θ (stαβ hθ)
    unfold DiskCutFreeMinimizing at m
    change framedExpMap g p (τ θ • diskCutFreeDir θ) = p at hψθ
    rw [hψθ, riemannianEDistOf_self, disk_cut_free_smul_dir_norm (τpos θ).le] at m
    exact (τpos θ).ne' ((ENNReal.ofReal_eq_zero.mp m.symm).antisymm (τpos θ).le)
  have pOut : p ∉ closure Ω' := fun hc =>
    pNotFr ⟨hc, by rw [openΩ'.interior_eq]; exact pNotIn⟩
  obtain ⟨w, hwΩ'⟩ := neΩ'
  obtain ⟨v, hv_dom, hv_eq, hv_min, -⟩ :=
    disk_cut_free_local_exists_min_in_closure g p nonpositive ha_dom hb_dom hab meet minα minβ
      openΩ compactΩ edge front_mem (subΩ' hwΩ')
  have pathCont : ContinuousOn (fun σ : ℝ => framedExpMap g p (σ • v)) (Icc 0 1) := fun σ hσ =>
    ((disk_cut_free_local_continuousAt g p (disk_cut_free_local_smul_mem g p hv_dom hσ)).comp
      (f := fun σ : ℝ => σ • v) (continuous_id.smul continuous_const).continuousAt).continuousWithinAt
  have atZero : framedExpMap g p ((0:ℝ) • v) = p := by
    rw [zero_smul]; exact disk_cut_free_exp_zero g p
  obtain ⟨σ, hσ, hfr⟩ := disk_cut_free_meets_frontier openΩ' pathCont
    ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩ (by rw [one_smul, hv_eq]; exact hwΩ')
    (by rw [atZero]; exact pOut)
  rcases eq_or_lt_of_le hσ.1 with e | pos
  · rw [← e, atZero] at hfr; exact pNotFr hfr
  rcases eq_or_lt_of_le hσ.2 with e | lt1
  · rw [e, one_smul, hv_eq] at hfr
    exact (disjoint_left.mp (disjoint_interior_frontier (s := Ω'))
      (by rw [openΩ'.interior_eq]; exact hwΩ')) hfr
  exact notInterior _ hfr v hv_dom hv_min σ ⟨pos, lt1⟩ rfl

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.disk_cut_free_local_arc_contradiction
