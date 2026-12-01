import TwoAxisHelicoid.DiskCutLocusFreeCutTime
import TwoAxisHelicoid.DiskCutLocusFreeJordan

/-!
# The cut locus inside a Jordan domain bounded by two minimizing geodesics

Let `exp_p (ρ e^{iα}) = exp_p (ρ e^{iβ}) = x`, `α < β < α + 2π`, be two minimizing geodesics of
length `ρ` on a surface with `K ≤ 0`, and let `Ω` be an open set whose frontier lies on the two
geodesics, which contains the small sector between the directions `α` and `β`, and whose closure
stays inside `B_{ρ₁}(p)`. Assume Jordan domains exist for simple loops in `closure Ω`.
`disk_cut_free_arc_contradiction` derives a contradiction:

1. for `θ ∈ (α, β)` the minimizing segment `exp_p (t e^{iθ})`, `0 < t < τ θ`, stays in `Ω`
   (it cannot meet the two geodesics, by `disk_cut_free_not_min_of_gt`), so its cut point
   `ψ θ = exp_p (τ θ e^{iθ})` lies in `closure Ω` and `τ θ < ρ₁`;
2. `ψ` is continuous (`disk_cut_free_cutTime_continuous`), locally injective (no conjugate
   points) and `ψ α = ψ β = x`, so it contains a simple loop `J` (`disk_cut_free_simple_subloop`);
3. `J` consists of cut points, which are not interior points of minimizing segments
   (`disk_cut_free_cut_point_not_interior`); but a minimizing segment from `p` to a point on the
   other side of `J` must cross `J` (`disk_cut_free_meets_frontier`).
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

theorem disk_cut_free_dir_inj {θ θ' : ℝ} (close : |θ - θ'| < 2 * π)
    (same : diskCutFreeDir θ = diskCutFreeDir θ') : θ = θ' := by
  unfold diskCutFreeDir at same
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp same
  have im := congrArg Complex.im hn
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
    Complex.I_re, mul_zero, add_zero, Complex.add_im, Complex.intCast_re, Complex.intCast_im,
    zero_mul, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, sub_zero] at im
  have diff : (n : ℝ) * (2 * π) = θ - θ' := by linarith
  have small : |(n : ℝ)| < 1 := by
    have h : |(n : ℝ)| * (2 * π) < 1 * (2 * π) := by
      rw [one_mul, ← abs_of_pos two_pi_pos, ← abs_mul, diff, abs_of_pos two_pi_pos]
      exact close
    exact lt_of_mul_lt_mul_right h two_pi_pos.le
  have zero : n = 0 := by
    have : |n| < 1 := by exact_mod_cast small
    exact Int.abs_lt_one_iff.mp this
  rw [zero, Int.cast_zero, zero_mul] at diff
  linarith

theorem disk_cut_free_smul_dir_inj {t : ℝ} (ht : 0 < t) {θ θ' : ℝ} (close : |θ - θ'| < 2 * π)
    (same : t • diskCutFreeDir θ = t • diskCutFreeDir θ') : θ = θ' :=
  disk_cut_free_dir_inj close (smul_right_injective ℂ ht.ne' same)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)] [PreconnectedSpace M]

/-- **No Jordan domain bounded by two minimizing geodesics.** -/
theorem disk_cut_free_arc_contradiction (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M)
    {R ρ₁ ρx α β : ℝ}
    (compact : IsCompact {x | riemannianEDistOf g p x ≤ ENNReal.ofReal R})
    (nonpositive : ∀ (x : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Z Z) v ≤ 0)
    (hρ₁R : ρ₁ < R) (hρx : 0 < ρx) (hρxρ₁ : ρx < ρ₁) (hαβ : α < β) (hβα : β < α + 2 * π)
    (minα : DiskCutFreeMinimizing g p (ρx • diskCutFreeDir α))
    (minβ : DiskCutFreeMinimizing g p (ρx • diskCutFreeDir β))
    (meet : framedExpMap g p (ρx • diskCutFreeDir α) = framedExpMap g p (ρx • diskCutFreeDir β))
    {Ω : Set M} (openΩ : IsOpen Ω)
    (bound : ∀ y ∈ closure Ω, riemannianEDistOf g p y < ENNReal.ofReal ρ₁)
    (edge : ∀ y ∈ frontier Ω, ∃ σ ∈ Icc (0:ℝ) 1,
      y = framedExpMap g p (σ • (ρx • diskCutFreeDir α)) ∨
        y = framedExpMap g p (σ • (ρx • diskCutFreeDir β)))
    (sector : ∃ ε > 0, ∀ θ ∈ Ioo α β, ∀ t ∈ Ioo (0:ℝ) ε,
      framedExpMap g p (t • diskCutFreeDir θ) ∈ Ω)
    (jordan : ∀ (ψ : ℝ → M) (s t : ℝ), s < t → ContinuousOn ψ (Icc s t) → InjOn ψ (Ico s t) →
      ψ s = ψ t → ψ '' Icc s t ⊆ closure Ω →
      ∃ Ω' : Set M, IsOpen Ω' ∧ frontier Ω' ⊆ ψ '' Icc s t ∧
        (∃ w ∈ Ω', riemannianEDistOf g p w < ENNReal.ofReal R) ∧
        (∃ w ∉ closure Ω', riemannianEDistOf g p w < ENNReal.ofReal R)) :
    False := by
  set τ := diskCutFreeCutTime g p ρ₁ with hτ
  have hρ₁ : 0 ≤ ρ₁ := (hρx.trans hρxρ₁).le
  have hρxI : ρx ∈ Icc 0 ρ₁ := ⟨hρx.le, hρxρ₁.le⟩
  have aR : ρx • diskCutFreeDir α ∈ ball (0:ℂ) R := disk_cut_free_smul_dir_mem hρ₁R hρxI α
  have bR : ρx • diskCutFreeDir β ∈ ball (0:ℂ) R := disk_cut_free_smul_dir_mem hρ₁R hρxI β
  have closeαβ : |α - β| < 2 * π := by
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hαβ)]; linarith
  have ab : ρx • diskCutFreeDir α ≠ ρx • diskCutFreeDir β := fun e =>
    hαβ.ne (disk_cut_free_smul_dir_inj hρx closeαβ e)
  have τα : τ α = ρx := disk_cut_free_cutTime_eq_of_pair g p compact nonpositive hρ₁ hρ₁R hρxI
    hρx bR ab meet minα minβ
  have τβ : τ β = ρx := disk_cut_free_cutTime_eq_of_pair g p compact nonpositive hρ₁ hρ₁R hρxI
    hρx aR (Ne.symm ab) meet.symm minβ minα
  have memτ (θ : ℝ) := disk_cut_free_cutTime_mem g p compact hρ₁ hρ₁R θ
  have τpos (θ : ℝ) : 0 < τ θ :=
    disk_cut_free_cutTime_pos g p compact nonpositive (hρx.trans hρxρ₁) hρ₁R θ
  have qR (θ : ℝ) : τ θ • diskCutFreeDir θ ∈ ball (0:ℂ) R :=
    disk_cut_free_smul_dir_mem hρ₁R (memτ θ).1 θ
  -- 1. rays strictly inside the sector avoid the two geodesics before their cut point
  have avoid : ∀ θ ∈ Ioo α β, ∀ t ∈ Ioo 0 (τ θ),
      framedExpMap g p (t • diskCutFreeDir θ) ∉ frontier Ω := by
    intro θ hθ t ht hfr
    have tI : t ∈ Icc 0 ρ₁ := ⟨ht.1.le, ht.2.le.trans (memτ θ).1.2⟩
    have uR : t • diskCutFreeDir θ ∈ ball (0:ℂ) R := disk_cut_free_smul_dir_mem hρ₁R tI θ
    have minu : DiskCutFreeMinimizing g p (t • diskCutFreeDir θ) :=
      disk_cut_free_cutTime_min g p compact hρ₁ hρ₁R θ ⟨ht.1.le, ht.2.le⟩
    have stop (u' : ℂ) (hu' : u' ∈ ball (0:ℂ) R) (ne : t • diskCutFreeDir θ ≠ u')
        (same : framedExpMap g p (t • diskCutFreeDir θ) = framedExpMap g p u')
        (minu' : DiskCutFreeMinimizing g p u') : False := by
      have key := disk_cut_free_not_min_of_gt g p compact nonpositive uR hu' ne same minu minu'
        (t := τ θ / t) ((one_lt_div ht.1).mpr ht.2) (by
          rw [smul_smul, div_mul_cancel₀ _ ht.1.ne']; exact qR θ)
      rw [smul_smul, div_mul_cancel₀ _ ht.1.ne'] at key
      exact key (memτ θ).2
    obtain ⟨σ, hσ, h | h⟩ := edge _ hfr
    · have mR := smul_mem_centered_ball_of_mem_unit_interval aR hσ
      have mmin := disk_cut_free_min_smul g p compact aR minα hσ
      refine stop _ mR (fun e => ?_) h mmin
      have norms := disk_cut_free_min_norm_eq g p h minu mmin
      rw [disk_cut_free_smul_dir_norm ht.1.le, smul_smul,
        disk_cut_free_smul_dir_norm (mul_nonneg hσ.1 hρx.le)] at norms
      rw [smul_smul, ← norms] at e
      have := disk_cut_free_smul_dir_inj ht.1 (by
        rw [abs_of_pos (sub_pos.mpr hθ.1)]; linarith [hθ.2]) e
      exact hθ.1.ne' this
    · have mR := smul_mem_centered_ball_of_mem_unit_interval bR hσ
      have mmin := disk_cut_free_min_smul g p compact bR minβ hσ
      refine stop _ mR (fun e => ?_) h mmin
      have norms := disk_cut_free_min_norm_eq g p h minu mmin
      rw [disk_cut_free_smul_dir_norm ht.1.le, smul_smul,
        disk_cut_free_smul_dir_norm (mul_nonneg hσ.1 hρx.le)] at norms
      rw [smul_smul, ← norms] at e
      have := disk_cut_free_smul_dir_inj ht.1 (by
        rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hθ.2)]; linarith [hθ.1]) e
      exact hθ.2.ne this
  -- the open segments lie in `Ω`
  obtain ⟨ε, εpos, hsector⟩ := sector
  have segment : ∀ θ ∈ Ioo α β, ∀ t ∈ Ioo 0 (τ θ),
      framedExpMap g p (t • diskCutFreeDir θ) ∈ Ω := by
    intro θ hθ t ht
    by_contra notIn
    set t₀ := min (ε / 2) (t / 2) with ht₀
    have t₀pos : 0 < t₀ := lt_min (by linarith) (by linarith [ht.1])
    have t₀t : t₀ < t := (min_le_right _ _).trans_lt (by linarith [ht.1])
    have inΩ : framedExpMap g p (t₀ • diskCutFreeDir θ) ∈ Ω :=
      hsector θ hθ t₀ ⟨t₀pos, (min_le_left _ _).trans_lt (by linarith)⟩
    have cont : ContinuousOn (fun σ : ℝ => framedExpMap g p (σ • diskCutFreeDir θ)) (Icc t₀ t) := by
      intro σ hσ
      have σI : σ ∈ Icc 0 ρ₁ := ⟨t₀pos.le.trans hσ.1, hσ.2.trans (ht.2.le.trans (memτ θ).1.2)⟩
      exact ((disk_cut_free_continuousAt g p compact (disk_cut_free_smul_dir_mem hρ₁R σI θ)).comp
        (f := fun σ : ℝ => σ • diskCutFreeDir θ)
        (continuous_id.smul continuous_const).continuousAt).continuousWithinAt
    by_cases fr : framedExpMap g p (t • diskCutFreeDir θ) ∈ frontier Ω
    · exact avoid θ hθ t ht fr
    · have outside : framedExpMap g p (t • diskCutFreeDir θ) ∉ closure Ω := by
        intro hc
        apply fr
        refine ⟨hc, ?_⟩
        rw [openΩ.interior_eq]
        exact notIn
      obtain ⟨σ, hσ, hσfr⟩ := disk_cut_free_meets_frontier openΩ cont
        ⟨le_rfl, t₀t.le⟩ ⟨t₀t.le, le_rfl⟩ inΩ outside
      exact avoid θ hθ σ ⟨t₀pos.trans_le hσ.1, hσ.2.trans_lt ht.2⟩ hσfr
  -- the cut points of the sector lie in `closure Ω`, so their cut times are below `ρ₁`
  set ψ : ℝ → M := fun θ => framedExpMap g p (τ θ • diskCutFreeDir θ) with hψ
  have endpoint : ∀ θ ∈ Ioo α β, ψ θ ∈ closure Ω := by
    intro θ hθ
    have contAt : ContinuousAt (fun t : ℝ => framedExpMap g p (t • diskCutFreeDir θ)) (τ θ) :=
      (disk_cut_free_continuousAt g p compact (qR θ)).comp (f := fun t : ℝ => t • diskCutFreeDir θ)
        (continuous_id.smul continuous_const).continuousAt
    have lim := contAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (τ θ)))
    refine mem_closure_of_tendsto lim ?_
    filter_upwards [Ioo_mem_nhdsLT (τpos θ)] with t ht
    exact segment θ hθ t ht
  have cutBound : ∀ θ ∈ Icc α β, τ θ < ρ₁ := by
    intro θ hθ
    rcases eq_or_lt_of_le hθ.1 with e | lt₁
    · rw [← e, τα]; exact hρxρ₁
    rcases eq_or_lt_of_le hθ.2 with e | lt₂
    · rw [e, τβ]; exact hρxρ₁
    have d := bound _ (endpoint θ ⟨lt₁, lt₂⟩)
    have m := (memτ θ).2
    unfold DiskCutFreeMinimizing at m
    change riemannianEDistOf g p (framedExpMap g p (τ θ • diskCutFreeDir θ)) < _ at d
    rw [m, disk_cut_free_smul_dir_norm (memτ θ).1.1] at d
    exact (ENNReal.ofReal_lt_ofReal_iff'.mp d).1
  -- 2. the cut curve is a continuous, locally injective loop
  have qCont : Continuous fun θ : ℝ => τ θ • diskCutFreeDir θ :=
    (disk_cut_free_cutTime_continuous g p compact nonpositive hρ₁ hρ₁R).smul
      disk_cut_free_dir_continuous
  have ψCont : Continuous ψ := continuous_iff_continuousAt.mpr fun θ =>
    (disk_cut_free_continuousAt g p compact (qR θ)).comp
      (f := fun θ : ℝ => τ θ • diskCutFreeDir θ) qCont.continuousAt
  have qInj : InjOn (fun θ : ℝ => τ θ • diskCutFreeDir θ) (Icc α β) := by
    intro θ hθ θ' hθ' same
    have norms := congrArg norm same
    simp only at norms
    rw [disk_cut_free_smul_dir_norm (memτ θ).1.1, disk_cut_free_smul_dir_norm (memτ θ').1.1]
      at norms
    change τ θ = τ θ' at norms
    simp only at same
    rw [norms] at same
    refine disk_cut_free_smul_dir_inj (τpos θ') ?_ same
    rw [abs_lt]
    constructor <;> linarith [hθ.1, hθ.2, hθ'.1, hθ'.2]
  have localInj : ∀ θ₀ ∈ Icc α β, ∃ δ > 0, InjOn ψ (Icc α β ∩ ball θ₀ δ) := by
    intro θ₀ hθ₀
    obtain ⟨U, hU, inj⟩ := disk_cut_free_locally_injective g p compact nonpositive (qR θ₀)
    obtain ⟨δ, δpos, hδ⟩ := Metric.mem_nhds_iff.mp (qCont.continuousAt.preimage_mem_nhds hU)
    refine ⟨δ, δpos, fun θ hθ θ' hθ' same => qInj hθ.1 hθ'.1 (inj (hδ hθ.2) (hδ hθ'.2) same)⟩
  have closes : ψ α = ψ β := by
    simp only [hψ]
    rw [τα, τβ]
    exact meet
  obtain ⟨s, t, hαs, hst, htβ, hψst, hinj⟩ :=
    disk_cut_free_simple_subloop hαβ ψCont.continuousOn localInj closes
  have stαβ : Icc s t ⊆ Icc α β := Icc_subset_Icc hαs htβ
  -- the loop lies in `closure Ω`
  have loopIn : ψ '' Icc s t ⊆ closure Ω := by
    rintro _ ⟨θ, hθ, rfl⟩
    have hθ' := stαβ hθ
    have inCl : θ ∈ closure (Ioo α β) := by rw [closure_Ioo hαβ.ne]; exact hθ'
    have := (ψCont.continuousAt.continuousWithinAt (s := Ioo α β)).mem_closure_image inCl
    have sub : ψ '' Ioo α β ⊆ closure Ω := by
      rintro _ ⟨θ, hθ, rfl⟩; exact endpoint θ hθ
    exact closure_minimal sub isClosed_closure this
  obtain ⟨Ω', openΩ', frontΩ', ⟨w, hwΩ', dw⟩, ⟨w', hw', dw'⟩⟩ :=
    jordan ψ s t hst ψCont.continuousOn hinj hψst loopIn
  -- 3. the loop consists of cut points
  have notInterior : ∀ y ∈ frontier Ω', ∀ v ∈ ball (0:ℂ) R, DiskCutFreeMinimizing g p v →
      ∀ σ ∈ Ioo (0:ℝ) 1, framedExpMap g p (σ • v) ≠ y := by
    intro y hy v hv minv σ hσ
    obtain ⟨θ, hθ, rfl⟩ := frontΩ' hy
    exact disk_cut_free_cut_point_not_interior g p compact nonpositive hρ₁ hρ₁R
      (cutBound θ (stαβ hθ)) hv minv hσ
  have pNot : p ∉ frontier Ω' := by
    intro hp
    obtain ⟨θ, -, hθ⟩ := frontΩ' hp
    have m := (memτ θ).2
    unfold DiskCutFreeMinimizing at m
    change framedExpMap g p (τ θ • diskCutFreeDir θ) = p at hθ
    rw [hθ, riemannianEDistOf_self, disk_cut_free_smul_dir_norm (memτ θ).1.1] at m
    exact (τpos θ).ne' ((ENNReal.ofReal_eq_zero.mp m.symm).antisymm (memτ θ).1.1)
  have pathCont (u : ℂ) (hu : u ∈ ball (0:ℂ) R) :
      ContinuousOn (fun σ : ℝ => framedExpMap g p (σ • u)) (Icc 0 1) := fun σ hσ =>
    ((disk_cut_free_continuousAt g p compact
      (smul_mem_centered_ball_of_mem_unit_interval hu hσ)).comp
      (f := fun σ : ℝ => σ • u) (continuous_id.smul continuous_const).continuousAt).continuousWithinAt
  have atZero (u : ℂ) : framedExpMap g p ((0:ℝ) • u) = p := by
    rw [zero_smul]; exact disk_cut_free_exp_zero g p
  by_cases hp : p ∈ Ω'
  · obtain ⟨u, hu, hue, humin⟩ := disk_cut_free_exists_min g p compact nonpositive dw'
    obtain ⟨σ, hσ, hfr⟩ := disk_cut_free_meets_frontier openΩ' (pathCont u hu)
      ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ (by rw [atZero]; exact hp)
      (by rw [one_smul, hue]; exact hw')
    rcases eq_or_lt_of_le hσ.1 with e | pos
    · rw [← e, atZero] at hfr; exact pNot hfr
    rcases eq_or_lt_of_le hσ.2 with e | lt1
    · rw [e, one_smul, hue] at hfr; exact hw' (frontier_subset_closure hfr)
    exact notInterior _ hfr u hu humin σ ⟨pos, lt1⟩ rfl
  · have pOut : p ∉ closure Ω' := by
      intro hc
      exact pNot ⟨hc, by rw [openΩ'.interior_eq]; exact hp⟩
    obtain ⟨u, hu, hue, humin⟩ := disk_cut_free_exists_min g p compact nonpositive dw
    obtain ⟨σ, hσ, hfr⟩ := disk_cut_free_meets_frontier openΩ' (pathCont u hu)
      ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩ (by rw [one_smul, hue]; exact hwΩ')
      (by rw [atZero]; exact pOut)
    rcases eq_or_lt_of_le hσ.1 with e | pos
    · rw [← e, atZero] at hfr; exact pNot hfr
    rcases eq_or_lt_of_le hσ.2 with e | lt1
    · rw [e, one_smul, hue] at hfr
      exact (disjoint_left.mp (disjoint_interior_frontier (s := Ω'))
        (by rw [openΩ'.interior_eq]; exact hwΩ')) hfr
    exact notInterior _ hfr u hu humin σ ⟨pos, lt1⟩ rfl

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.disk_cut_free_dir_inj
#print axioms TwoAxisHelicoid.disk_cut_free_arc_contradiction
