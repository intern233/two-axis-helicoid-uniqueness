import TwoAxisHelicoid.ParamDiskRecoveryDistanceCrosscut

/-!
# CM I Lemma II.3.8 (1) and the recovery distance on the parameter disk, without E or I

Props 4.5, 4.6 and Cor 4.7 of `audit/independent-annals-20261127/spacer-route-maxprinciple.md`
(§4, §7).

Setting: `F` continuous on the closed unit disk with harmonic first coordinate `x₁` on the open
disk; the strip `φ` (data (G1)–(G5), injectivity (G2) included) over `[s, 2s] × [-Nπ, Nπ]`;
the near boundary `Near ⊆ sphere 0 1`, preconnected (B1), in the slab `|x₁| ≤ a` (B2); CM's `η`
as a continuum from the inner edge whose circle points lie in `Near` (E). These are the F6
inputs and they are explicit hypotheses.

* `param_disk_recov_crosscut_of_sigma`: for odd `i < j` and arcs `σ_i, σ_j` (as produced by
  `param_disk_sep_lemmaII38_sigma`), the crosscut `κ_{ij}` and its region `W` (inside of
  `κ_{ij} ∪ α_{ij}`); the disjointness needed is Lemma II.3.8 (2) for the pair `(i, j)`.
* `param_disk_recov_lemmaII38_one` (Prop 4.5, target `lemmaII38_one_paramDisk`, CM I Lemma
  II.3.8 (1)): every path in the closed disk from `z₀ = φ_M (3s, 0)` (the end of CM's `γ₀` on
  the extended middle sheet `φ_M`) to `Near` avoiding `{|Π| = 2s}` meets every `σ_k` with
  `k > 0` or every `σ_k` with `k < 0`.
* `param_disk_recov_lemmaII38_meets` (Prop 4.6, target `lemmaII38_recovery_meets_paramDisk`):
  a point `p` reached from the strip point `φ (ρ', θ_p)` (`3s/2 < ρ' ≤ 2s`,
  `θ_p ∈ (-Nπ, Nπ)`) through a preconnected set in `{|Π| > 3s/2, x₁ ≥ -7s/4}` of the open disk
  that avoids the extreme radial segments: every path from `p` to `Near` meets
  `{x₁ ≤ -3s/2} ∪ {|Π| = 3s/2}`. Only the extreme pair `(-N, N)` of Lemma II.3.8 (2) is used
  (`N` odd). `param_disk_recov_lemmaII38_meets_of_joinedIn` is the path form of the spec.
* `param_disk_recov_lemmaII38_distance` (Cor 4.7, target
  `lemmaII38_recovery_distance_paramDisk`): every point of the glued strip with radius
  `≥ 7s/4` (on `φ` or on a radially star-shaped continuation `φc` over `[2s, 3s]`, which need not
  be injective) has Euclidean length distance `≥ min (ρ_p - 3s/2) (3s/2 - a) (7s/4 - a)` to
  `Near`; `param_disk_recov_far_length` is the far-boundary bound `≥ R_f - ‖F p‖`.

Neither embeddedness (E) nor the absence of branch points (I) of the disk is used.
-/

set_option autoImplicit false

namespace TwoAxisHelicoid
open Set Metric Filter Topology InnerProductSpace
open scoped Topology

/-- A point of the strip on the radial segment at an odd angle `kπ` with `x₁ < c` is joined to
`y_k = φ (2s, kπ)` inside `closedBall 0 1 ∩ {x₁ < c}`. -/
theorem param_disk_recov_radial_join {F : ℂ → Fin 3 → ℝ} {φ : ℝ × ℝ → ℂ} {s : ℝ} {N : ℕ}
    (strip : param_disk_minp_strip F φ s (2 * s) (-((N:ℝ) * Real.pi)) ((N:ℝ) * Real.pi))
    {k : ℤ} (oddK : Odd k)
    (hk : (k:ℝ) * Real.pi ∈ Icc (-((N:ℝ) * Real.pi)) ((N:ℝ) * Real.pi))
    {ρ : ℝ} (hρ : ρ ∈ Icc s (2 * s)) {c : ℝ} (low : -ρ < c) :
    JoinedIn {z | z ∈ closedBall (0:ℂ) 1 ∧ F z 0 < c} (φ (ρ, (k:ℝ) * Real.pi))
      (φ (2 * s, (k:ℝ) * Real.pi)) := by
  refine param_disk_sep_strip_join_corner strip (x := (ρ, (k:ℝ) * Real.pi)) ⟨hρ, hk⟩ ?_ oddK
    (by simp only [sub_self, abs_zero]; exact Real.pi_div_two_pos) hk
  show ρ * Real.cos ((k:ℝ) * Real.pi) < c
  rw [param_disk_sep_cos_odd oddK]
  linarith

/-- **The crosscut `κ_{ij}` and its region**, assembled from two arcs `σ_i, σ_j` (Props 4.5–4.6,
steps 1–3). For odd `i < j` with `-N ≤ i`, `j ≤ N`, and arcs `σ_i, σ_j` from `y_i, y_j` to the
unit circle in `{x₁ < -7s/4}`, there are `κ` (contained in `σ_i ∪ σ_j` and the strip pieces
`φ ({3s/2} × [iπ, jπ])`, `φ ([3s/2, 2s] × {iπ, jπ})`) and `W` such that the outer side of
`Γ_{ij}` lies in `W`, preconnected subsets of the open disk missing `κ` and meeting `W` lie in
`W`, and paths of the closed disk from `W` to `Near` meet `κ`. -/
theorem param_disk_recov_crosscut_of_sigma {F : ℂ → Fin 3 → ℝ}
    (continuousF : ContinuousOn F (closedBall (0:ℂ) 1))
    (harmonic₁ : ∀ z ∈ ball (0:ℂ) 1, HarmonicAt (fun w => F w 0) z)
    {φ : ℝ × ℝ → ℂ} {s : ℝ} {N : ℕ}
    (strip : param_disk_minp_strip F φ s (2 * s) (-((N:ℝ) * Real.pi)) ((N:ℝ) * Real.pi))
    {Near : Set ℂ} (nearSphere : Near ⊆ sphere (0:ℂ) 1) (connNear : IsPreconnected Near)
    {a : ℝ} (nearSlab : ∀ z ∈ Near, |F z 0| ≤ a) (ha : a < 7 * s / 4)
    {θη : ℝ} (hθη : θη ∈ Icc (-((N:ℝ) * Real.pi)) ((N:ℝ) * Real.pi))
    (eta : param_disk_recov_escape F Near s (φ (s, θη)))
    {i j : ℤ} (oddI : Odd i) (oddJ : Odd j) (lt : i < j) (lowI : -(N:ℤ) ≤ i) (highJ : j ≤ N)
    {σi σj : Set ℂ} {zi zj : ℂ}
    (arcI : param_disk_sep_arc σi (φ (2 * s, (i:ℝ) * Real.pi)) zi)
    (arcJ : param_disk_sep_arc σj (φ (2 * s, (j:ℝ) * Real.pi)) zj)
    (levelI : σi ⊆ {q | q ∈ closedBall (0:ℂ) 1 ∧ F q 0 < -(7 * s / 4)})
    (levelJ : σj ⊆ {q | q ∈ closedBall (0:ℂ) 1 ∧ F q 0 < -(7 * s / 4)})
    (rimI : zi ∈ sphere (0:ℂ) 1 ∧ σi \ {zi} ⊆ ball (0:ℂ) 1)
    (rimJ : zj ∈ sphere (0:ℂ) 1 ∧ σj \ {zj} ⊆ ball (0:ℂ) 1) :
    ∃ κ W : Set ℂ,
      κ ⊆ (σi ∪ σj) ∪ φ '' ({3 * s / 2} ×ˢ uIcc ((i:ℝ) * Real.pi) ((j:ℝ) * Real.pi) ∪
          Icc (3 * s / 2) (2 * s) ×ˢ {(i:ℝ) * Real.pi, (j:ℝ) * Real.pi}) ∧
      (∀ θ ∈ Ioo ((i:ℝ) * Real.pi) ((j:ℝ) * Real.pi), ∃ ε > 0,
        ∀ ρ ∈ Ioo (3 * s / 2) (3 * s / 2 + ε), φ (ρ, θ) ∈ W) ∧
      (∀ S : Set ℂ, IsPreconnected S → S ⊆ ball (0:ℂ) 1 → Disjoint S κ →
        ∀ w ∈ S, w ∈ W → S ⊆ W) ∧
      (∀ (p q : ℂ) (ν : Path p q), (∀ t, ν t ∈ closedBall (0:ℂ) 1) → p ∈ W → q ∈ Near →
        ∃ t, ν t ∈ κ) := by
  have spos : 0 < s := strip.pos
  have πpos := Real.pi_pos
  have ijR : (i:ℝ) < j := by exact_mod_cast lt
  have lowR : -(N:ℝ) ≤ i := by exact_mod_cast lowI
  have highR : (j:ℝ) ≤ N := by exact_mod_cast highJ
  have hi : (i:ℝ) * Real.pi ∈ Icc (-((N:ℝ) * Real.pi)) ((N:ℝ) * Real.pi) := by
    have h1 := mul_le_mul_of_nonneg_right lowR πpos.le
    have h2 := mul_le_mul_of_nonneg_right (ijR.le.trans highR) πpos.le
    exact ⟨by linarith, h2⟩
  have hj : (j:ℝ) * Real.pi ∈ Icc (-((N:ℝ) * Real.pi)) ((N:ℝ) * Real.pi) := by
    have h1 := mul_le_mul_of_nonneg_right (lowR.trans ijR.le) πpos.le
    have h2 := mul_le_mul_of_nonneg_right highR πpos.le
    exact ⟨by linarith, h2⟩
  -- Lemma II.3.8 (2) for the pair `(i, j)` at the level `-7s/4`
  have notJoined := param_disk_sep_lemmaII38_two continuousF harmonic₁ strip hθη eta.toSep
    oddI oddJ lt lowI highJ (c := -(7 * s / 4)) (by linarith)
  have disjIJ : Disjoint σi σj := by
    rw [Set.disjoint_left]
    intro v vi vj
    exact notJoined (((arcI.joinedIn arcI.left_mem vi).mono levelI).trans
      ((arcJ.joinedIn vj arcJ.left_mem).mono levelJ))
  have radialMeets : ∀ {k : ℤ}, Odd k →
      (k:ℝ) * Real.pi ∈ Icc (-((N:ℝ) * Real.pi)) ((N:ℝ) * Real.pi) →
      ∀ v ∈ φ '' (Icc (3 * s / 2) (2 * s) ×ˢ {(k:ℝ) * Real.pi}), F v 0 < -(7 * s / 4) →
      JoinedIn {z | z ∈ closedBall (0:ℂ) 1 ∧ F z 0 < -(7 * s / 4)} v
        (φ (2 * s, (k:ℝ) * Real.pi)) := by
    rintro k oddK hk _ ⟨x, ⟨x1, x2⟩, rfl⟩ hv
    rw [mem_singleton_iff] at x2
    have xEq : x = (x.1, (k:ℝ) * Real.pi) := Prod.ext rfl x2
    rw [xEq] at hv ⊢
    rw [param_disk_minp_strip_coord0 strip (x := (x.1, (k:ℝ) * Real.pi))
      ⟨⟨by linarith [x1.1], x1.2⟩, hk⟩] at hv
    simp only at hv
    rw [param_disk_sep_cos_odd oddK] at hv
    exact param_disk_recov_radial_join strip oddK hk ⟨by linarith [x1.1], x1.2⟩ (by linarith)
  have disjIradJ : Disjoint σi (φ '' (Icc (3 * s / 2) (2 * s) ×ˢ {(j:ℝ) * Real.pi})) := by
    rw [Set.disjoint_left]
    intro v vi vR
    exact notJoined (((arcI.joinedIn arcI.left_mem vi).mono levelI).trans
      (radialMeets oddJ hj v vR (levelI vi).2))
  have disjJradI : Disjoint σj (φ '' (Icc (3 * s / 2) (2 * s) ×ˢ {(i:ℝ) * Real.pi})) := by
    rw [Set.disjoint_left]
    intro v vj vR
    exact notJoined ((radialMeets oddI hi v vR (levelJ vj).2).symm.trans
      ((arcJ.joinedIn vj arcJ.left_mem).mono levelJ))
  -- the arms and the crosscut
  obtain ⟨Ai, subI, armI⟩ := param_disk_recov_arm strip oddI hi arcI levelI rimI.1
  obtain ⟨Aj, subJ, armJ⟩ := param_disk_recov_arm strip oddJ hj arcJ levelJ rimJ.1
  obtain ⟨arcκ, subκ, rimκ, κsub⟩ := param_disk_recov_crosscut_arc strip lt hi hj levelI levelJ
    rimI.2 rimJ.2 disjIJ disjIradJ disjJradI subI subJ armI armJ
  have zne : zi ≠ zj := fun h =>
    Set.disjoint_left.mp disjIJ arcI.right_mem (h ▸ arcJ.right_mem)
  have farZ : ∀ {σ : Set ℂ} {z : ℂ}, σ ⊆ {q | q ∈ closedBall (0:ℂ) 1 ∧ F q 0 < -(7 * s / 4)} →
      z ∈ σ → z ∉ Near := by
    intro σ z level zσ zNear
    have h1 := (level zσ).2
    have h2 := nearSlab z zNear
    linarith [neg_abs_le (F z 0)]
  have κstrip : (Ai ∪ φ '' ({3 * s / 2} ×ˢ uIcc ((i:ℝ) * Real.pi) ((j:ℝ) * Real.pi))) ∪ Aj ⊆
      {q | F q 0 < -(7 * s / 4)} ∪
        φ '' ({3 * s / 2} ×ˢ uIcc ((i:ℝ) * Real.pi) ((j:ℝ) * Real.pi) ∪
          Icc (3 * s / 2) (2 * s) ×ˢ {(i:ℝ) * Real.pi, (j:ℝ) * Real.pi}) := by
    intro v hv
    rcases κsub hv with (vi | vj) | vS
    · exact Or.inl (levelI vi).2
    · exact Or.inl (levelJ vj).2
    · exact Or.inr vS
  obtain ⟨W, outer, absorb, exit⟩ := param_disk_recov_crosscut_region strip lt hi hj arcκ subκ
    rimκ (fun v hv => Or.inl (Or.inr hv)) κstrip nearSphere connNear rimI.1 rimJ.1 zne
    (farZ levelI arcI.right_mem) (farZ levelJ arcJ.right_mem) hθη eta
  exact ⟨_, W, κsub, outer, absorb, exit⟩

/-- **CM I Lemma II.3.8 (1) on the parameter disk (Prop 4.5).** Let `σ_k` (odd `k`, `|k| ≤ N`)
be arcs from `y_k = φ (2s, kπ)` to the unit circle in `{x₁ < -7s/4}` (e.g. those of
`param_disk_sep_lemmaII38_sigma`), and `φ_M` a continuation of the middle sheet over
`[2s, 3s] × [0, π/4]` (continuous into the open disk, `Π ∘ F ∘ φ_M` the polar map, glued to `φ`
at `(2s, π/4)`). Then every path in the closed disk from `z₀ = φ_M (3s, 0)` to the near boundary
along which `|Π| ≠ 2s` meets every `σ_k` with `k > 0`, or every `σ_k` with `k < 0`. -/
theorem param_disk_recov_lemmaII38_one {F : ℂ → Fin 3 → ℝ}
    (continuousF : ContinuousOn F (closedBall (0:ℂ) 1))
    (harmonic₁ : ∀ z ∈ ball (0:ℂ) 1, HarmonicAt (fun w => F w 0) z)
    {φ : ℝ × ℝ → ℂ} {s : ℝ} {N : ℕ}
    (strip : param_disk_minp_strip F φ s (2 * s) (-((N:ℝ) * Real.pi)) ((N:ℝ) * Real.pi))
    {Near : Set ℂ} (nearSphere : Near ⊆ sphere (0:ℂ) 1) (connNear : IsPreconnected Near)
    {a : ℝ} (nearSlab : ∀ z ∈ Near, |F z 0| ≤ a) (ha : a < 7 * s / 4)
    {θη : ℝ} (hθη : θη ∈ Icc (-((N:ℝ) * Real.pi)) ((N:ℝ) * Real.pi))
    (eta : param_disk_recov_escape F Near s (φ (s, θη)))
    {σ : ℤ → Set ℂ} {z : ℤ → ℂ}
    (arcσ : ∀ k : ℤ, Odd k → -(N:ℤ) ≤ k → k ≤ N →
      param_disk_sep_arc (σ k) (φ (2 * s, (k:ℝ) * Real.pi)) (z k))
    (levelσ : ∀ k : ℤ, Odd k → -(N:ℤ) ≤ k → k ≤ N →
      σ k ⊆ {q | q ∈ closedBall (0:ℂ) 1 ∧ F q 0 < -(7 * s / 4)})
    (rimσ : ∀ k : ℤ, Odd k → -(N:ℤ) ≤ k → k ≤ N →
      z k ∈ sphere (0:ℂ) 1 ∧ σ k \ {z k} ⊆ ball (0:ℂ) 1)
    {φM : ℝ × ℝ → ℂ} (contM : ContinuousOn φM (Icc (2 * s) (3 * s) ×ˢ Icc 0 (Real.pi / 4)))
    (diskM : MapsTo φM (Icc (2 * s) (3 * s) ×ˢ Icc 0 (Real.pi / 4)) (ball (0:ℂ) 1))
    (glueM : φM (2 * s, Real.pi / 4) = φ (2 * s, Real.pi / 4))
    (polarM : ∀ x ∈ Icc (2 * s) (3 * s) ×ˢ Icc 0 (Real.pi / 4),
      spatialGraphProjection 0 1 (F (φM x)) = param_disk_minp_polar x)
    {q : ℂ} (nearQ : q ∈ Near) (ν : Path (φM (3 * s, 0)) q)
    (inDisk : ∀ t, ν t ∈ closedBall (0:ℂ) 1)
    (avoid : ∀ t, ‖spatialGraphProjection 0 1 (F (ν t))‖ ≠ 2 * s) :
    (∀ k : ℤ, Odd k → 0 < k → k ≤ N → ∃ t, ν t ∈ σ k) ∨
      (∀ k : ℤ, Odd k → k < 0 → -(N:ℤ) ≤ k → ∃ t, ν t ∈ σ k) := by
  have spos : 0 < s := strip.pos
  have πpos := Real.pi_pos
  have hπ := Real.pi_gt_three
  by_contra hcon
  obtain ⟨j₀, oddJ, posJ, highJ, missJ⟩ : ∃ j : ℤ, Odd j ∧ 0 < j ∧ j ≤ N ∧ ∀ t, ν t ∉ σ j := by
    by_contra h'
    apply hcon
    left
    intro k ok kp kN
    by_contra hk
    exact h' ⟨k, ok, kp, kN, fun t ht => hk ⟨t, ht⟩⟩
  obtain ⟨i₀, oddI, negI, lowI, missI⟩ :
      ∃ i : ℤ, Odd i ∧ i < 0 ∧ -(N:ℤ) ≤ i ∧ ∀ t, ν t ∉ σ i := by
    by_contra h'
    apply hcon
    right
    intro k ok kn kN
    by_contra hk
    exact h' ⟨k, ok, kn, kN, fun t ht => hk ⟨t, ht⟩⟩
  have ltIJ : i₀ < j₀ := negI.trans posJ
  have lowJ : -(N:ℤ) ≤ j₀ := by omega
  have highI : i₀ ≤ N := by omega
  obtain ⟨κ, W, κsub, outer, absorb, exit⟩ := param_disk_recov_crosscut_of_sigma continuousF
    harmonic₁ strip nearSphere connNear nearSlab ha hθη eta oddI oddJ ltIJ lowI highJ
    (arcσ i₀ oddI lowI highI) (arcσ j₀ oddJ lowJ highJ) (levelσ i₀ oddI lowI highI)
    (levelσ j₀ oddJ lowJ highJ) (rimσ i₀ oddI lowI highI) (rimσ j₀ oddJ lowJ highJ)
  -- the witness angle `π/4` lies strictly between `i₀π` and `j₀π`
  have iR : (i₀:ℝ) ≤ -1 := by exact_mod_cast (show i₀ ≤ -1 by omega)
  have jR : (1:ℝ) ≤ j₀ := by exact_mod_cast (show 1 ≤ j₀ by omega)
  have θmem : Real.pi / 4 ∈ Ioo ((i₀:ℝ) * Real.pi) ((j₀:ℝ) * Real.pi) := by
    have h1 := mul_le_mul_of_nonneg_right iR πpos.le
    have h2 := mul_le_mul_of_nonneg_right jR πpos.le
    exact ⟨by linarith, by linarith⟩
  obtain ⟨ε, εpos, outerW⟩ := outer _ θmem
  obtain ⟨ρ₀, hρ₀, ρ₀le⟩ : ∃ ρ₀ : ℝ, ρ₀ ∈ Ioo (3 * s / 2) (3 * s / 2 + ε) ∧ ρ₀ ≤ 2 * s :=
    ⟨3 * s / 2 + min ε (s / 2) / 2,
      ⟨by linarith [lt_min εpos (by linarith : 0 < s / 2)],
        by linarith [min_le_left ε (s / 2)]⟩, by linarith [min_le_right ε (s / 2)]⟩
  -- the path from the outer side to `z₀` through `φ` and `φ_M`
  have π4 : Real.pi / 4 ∈ Icc (-((N:ℝ) * Real.pi)) ((N:ℝ) * Real.pi) := by
    have hN : (1:ℝ) ≤ N := by exact_mod_cast (show (1:ℤ) ≤ N by omega)
    have h2 := mul_le_mul_of_nonneg_right hN πpos.le
    constructor <;> linarith
  have stripSub : Icc ρ₀ (2 * s) ×ˢ {Real.pi / 4} ⊆
      Icc s (2 * s) ×ˢ Icc (-((N:ℝ) * Real.pi)) ((N:ℝ) * Real.pi) :=
    prod_mono (Icc_subset_Icc (by linarith [hρ₀.1]) le_rfl) (singleton_subset_iff.mpr π4)
  have radMSub : Icc (2 * s) (3 * s) ×ˢ {Real.pi / 4} ⊆ Icc (2 * s) (3 * s) ×ˢ Icc 0 (Real.pi / 4) :=
    prod_mono subset_rfl (singleton_subset_iff.mpr ⟨by linarith, le_rfl⟩)
  have arcMSub : {3 * s} ×ˢ Icc 0 (Real.pi / 4) ⊆ Icc (2 * s) (3 * s) ×ˢ Icc 0 (Real.pi / 4) :=
    prod_mono (singleton_subset_iff.mpr ⟨by linarith, le_rfl⟩) subset_rfl
  have conn1 : IsPreconnected (φ '' (Icc ρ₀ (2 * s) ×ˢ {Real.pi / 4})) :=
    param_disk_sep_strip_image_preconnected strip ((convex_Icc _ _).prod (convex_singleton _))
      stripSub
  have conn2 : IsPreconnected (φM '' (Icc (2 * s) (3 * s) ×ˢ {Real.pi / 4})) :=
    ((convex_Icc _ _).prod (convex_singleton _)).isPreconnected.image φM (contM.mono radMSub)
  have conn3 : IsPreconnected (φM '' ({3 * s} ×ˢ Icc 0 (Real.pi / 4))) :=
    ((convex_singleton _).prod (convex_Icc _ _)).isPreconnected.image φM (contM.mono arcMSub)
  have join12' : φM (2 * s, Real.pi / 4) ∈ φM '' (Icc (2 * s) (3 * s) ×ˢ {Real.pi / 4}) :=
    mem_image_of_mem φM ⟨⟨le_rfl, by linarith⟩, mem_singleton _⟩
  have join12 : φ (2 * s, Real.pi / 4) ∈ φM '' (Icc (2 * s) (3 * s) ×ˢ {Real.pi / 4}) := by
    rw [← glueM]
    exact join12'
  have join1 : φ (2 * s, Real.pi / 4) ∈ φ '' (Icc ρ₀ (2 * s) ×ˢ {Real.pi / 4}) :=
    mem_image_of_mem φ ⟨⟨ρ₀le, le_rfl⟩, mem_singleton _⟩
  have join23 : φM (3 * s, Real.pi / 4) ∈ φM '' (Icc (2 * s) (3 * s) ×ˢ {Real.pi / 4}) :=
    mem_image_of_mem φM ⟨⟨by linarith, le_rfl⟩, mem_singleton _⟩
  have join3 : φM (3 * s, Real.pi / 4) ∈ φM '' ({3 * s} ×ˢ Icc 0 (Real.pi / 4)) :=
    mem_image_of_mem φM ⟨mem_singleton _, ⟨by linarith, le_rfl⟩⟩
  have connS : IsPreconnected ((φ '' (Icc ρ₀ (2 * s) ×ˢ {Real.pi / 4}) ∪
      φM '' (Icc (2 * s) (3 * s) ×ˢ {Real.pi / 4})) ∪ φM '' ({3 * s} ×ˢ Icc 0 (Real.pi / 4))) :=
    (conn1.union _ join1 join12 conn2).union _ (Or.inr join23) join3 conn3
  -- on this path `x₁ > 0` and `|Π| > 3s/2`
  have cosPos : ∀ θ ∈ Icc 0 (Real.pi / 4), 0 < Real.cos θ := fun θ hθ =>
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have values : ∀ v ∈ (φ '' (Icc ρ₀ (2 * s) ×ˢ {Real.pi / 4}) ∪
      φM '' (Icc (2 * s) (3 * s) ×ˢ {Real.pi / 4})) ∪ φM '' ({3 * s} ×ˢ Icc 0 (Real.pi / 4)),
      v ∈ ball (0:ℂ) 1 ∧ 0 < F v 0 ∧ 3 * s / 2 < ‖spatialGraphProjection 0 1 (F v)‖ := by
    have Mvalues : ∀ x ∈ Icc (2 * s) (3 * s) ×ˢ Icc 0 (Real.pi / 4),
        φM x ∈ ball (0:ℂ) 1 ∧ 0 < F (φM x) 0 ∧
          3 * s / 2 < ‖spatialGraphProjection 0 1 (F (φM x))‖ := by
      intro x hx
      have re := congrArg Complex.re (polarM x hx)
      rw [param_disk_minp_projection_re, param_disk_minp_polar_re] at re
      refine ⟨diskM hx, ?_, ?_⟩
      · rw [re]
        exact mul_pos (by linarith [hx.1.1]) (cosPos _ hx.2)
      · rw [polarM x hx, param_disk_minp_polar_norm (x := x) (by linarith [hx.1.1])]
        linarith [hx.1.1]
    rintro v ((⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩)
    · have xD := stripSub hx
      obtain ⟨x1, x2⟩ := hx
      rw [mem_singleton_iff] at x2
      refine ⟨strip.disk xD, ?_, ?_⟩
      · rw [param_disk_minp_strip_coord0 strip xD, x2]
        exact mul_pos (by linarith [x1.1, hρ₀.1]) (cosPos _ ⟨by linarith, le_rfl⟩)
      · rw [param_disk_minp_strip_radius strip xD]
        linarith [x1.1, hρ₀.1]
    · exact Mvalues x (radMSub hx)
    · exact Mvalues x (arcMSub hx)
  have stripValues : ∀ v ∈ φ '' ({3 * s / 2} ×ˢ uIcc ((i₀:ℝ) * Real.pi) ((j₀:ℝ) * Real.pi) ∪
      Icc (3 * s / 2) (2 * s) ×ˢ {(i₀:ℝ) * Real.pi, (j₀:ℝ) * Real.pi}),
      (‖spatialGraphProjection 0 1 (F v)‖ = 3 * s / 2 ∨ F v 0 < 0) ∧
        ‖spatialGraphProjection 0 1 (F v)‖ ≤ 2 * s := by
    have hNπ : 0 ≤ (N:ℝ) * Real.pi := mul_nonneg (Nat.cast_nonneg N) πpos.le
    have hiI : (i₀:ℝ) * Real.pi ∈ Icc (-((N:ℝ) * Real.pi)) ((N:ℝ) * Real.pi) := by
      have l1 : -(N:ℝ) ≤ i₀ := by exact_mod_cast lowI
      have l2 := mul_le_mul_of_nonneg_right l1 πpos.le
      have l3 := mul_le_mul_of_nonneg_right (le_trans iR (by linarith : (-1:ℝ) ≤ 0)) πpos.le
      exact ⟨by linarith, by linarith⟩
    have hjI : (j₀:ℝ) * Real.pi ∈ Icc (-((N:ℝ) * Real.pi)) ((N:ℝ) * Real.pi) := by
      have l1 : (j₀:ℝ) ≤ N := by exact_mod_cast highJ
      have l2 := mul_le_mul_of_nonneg_right l1 πpos.le
      have l3 := mul_le_mul_of_nonneg_right (le_trans (by linarith : (0:ℝ) ≤ 1) jR) πpos.le
      exact ⟨by linarith, by linarith⟩
    rintro _ ⟨x, hx, rfl⟩
    rcases hx with ⟨x1, x2⟩ | ⟨x1, x2⟩
    · rw [mem_singleton_iff] at x1
      have xD : x ∈ Icc s (2 * s) ×ˢ Icc (-((N:ℝ) * Real.pi)) ((N:ℝ) * Real.pi) :=
        ⟨⟨by linarith, by linarith⟩, uIcc_subset_Icc hiI hjI x2⟩
      rw [param_disk_minp_strip_radius strip xD, x1]
      exact ⟨Or.inl rfl, by linarith⟩
    · have hθ : x.2 ∈ Icc (-((N:ℝ) * Real.pi)) ((N:ℝ) * Real.pi) := by
        rcases x2 with h | h
        · rw [h]; exact hiI
        · rw [mem_singleton_iff.mp h]; exact hjI
      have xD : x ∈ Icc s (2 * s) ×ˢ Icc (-((N:ℝ) * Real.pi)) ((N:ℝ) * Real.pi) :=
        ⟨⟨by linarith [x1.1], x1.2⟩, hθ⟩
      rw [param_disk_minp_strip_radius strip xD, param_disk_minp_strip_coord0 strip xD]
      refine ⟨Or.inr ?_, x1.2⟩
      rcases x2 with h | h
      · rw [h, param_disk_sep_cos_odd oddI]
        linarith [x1.1]
      · rw [mem_singleton_iff.mp h, param_disk_sep_cos_odd oddJ]
        linarith [x1.1]
  have offS : Disjoint ((φ '' (Icc ρ₀ (2 * s) ×ˢ {Real.pi / 4}) ∪
      φM '' (Icc (2 * s) (3 * s) ×ˢ {Real.pi / 4})) ∪ φM '' ({3 * s} ×ˢ Icc 0 (Real.pi / 4))) κ := by
    rw [Set.disjoint_left]
    intro v vS vκ
    obtain ⟨-, vpos, vrad⟩ := values v vS
    rcases κsub vκ with (vi | vj) | vstrip
    · have := (levelσ i₀ oddI lowI highI vi).2
      linarith
    · have := (levelσ j₀ oddJ lowJ highJ vj).2
      linarith
    · rcases (stripValues v vstrip).1 with h | h
      · linarith
      · linarith
  have z₀W : φM (3 * s, 0) ∈ W := by
    have sub := absorb _ connS (fun v hv => (values v hv).1) offS (φ (ρ₀, Real.pi / 4))
      (Or.inl (Or.inl (mem_image_of_mem φ ⟨⟨le_rfl, ρ₀le⟩, mem_singleton _⟩)))
      (outerW ρ₀ hρ₀)
    exact sub (Or.inr (mem_image_of_mem φM ⟨mem_singleton _, ⟨le_rfl, by linarith⟩⟩))
  -- `ν` stays in `{|Π| > 2s}`
  have contRadius : Continuous fun t : unitInterval => ‖spatialGraphProjection 0 1 (F (ν t))‖ :=
    continuous_norm.comp ((spatialGraphProjection 0 1).continuous.comp
      (continuousF.comp_continuous ν.continuous inDisk))
  have start3 : ‖spatialGraphProjection 0 1 (F (ν 0))‖ = 3 * s := by
    rw [ν.source, polarM (3 * s, 0) ⟨⟨by linarith, le_rfl⟩, ⟨le_rfl, by linarith⟩⟩]
    exact param_disk_minp_polar_norm (x := (3 * s, 0)) (by show (0:ℝ) ≤ 3 * s; linarith)
  have big : ∀ t, 2 * s < ‖spatialGraphProjection 0 1 (F (ν t))‖ := by
    intro t
    by_contra hle
    have hlt : ‖spatialGraphProjection 0 1 (F (ν t))‖ < 2 * s :=
      lt_of_le_of_ne (not_lt.mp hle) (avoid t)
    obtain ⟨t', ht'⟩ := intermediate_value_univ t 0 contRadius
      ⟨hlt.le, by show 2 * s ≤ ‖spatialGraphProjection 0 1 (F (ν 0))‖; rw [start3]; linarith⟩
    exact avoid t' ht'
  obtain ⟨t, ht⟩ := exit _ _ ν inDisk z₀W nearQ
  rcases κsub ht with (hi | hj) | hstrip
  · exact missI t hi
  · exact missJ t hj
  · have := (stripValues _ hstrip).2
    linarith [big t]

/-- **The recovery distance, topological form (Prop 4.6).** Let `N` be odd, `p` a point reached
from the strip point `φ (ρ', θ_p)` (`3s/2 < ρ' ≤ 2s`, `θ_p ∈ (-Nπ, Nπ)`) through a preconnected set
`S` of the open disk on which `|Π| > 3s/2`, `x₁ ≥ -7s/4`, and which avoids the extreme radial
segments `φ ([3s/2, 2s] × {±Nπ})`. Then every path in the closed disk from `p` to the near
boundary meets `{x₁ ≤ -3s/2} ∪ {|Π| = 3s/2}`. Only the extreme pair `(-N, N)` of Lemma II.3.8 (2)
is used; the arcs `σ_{±N}` are constructed (T11). -/
theorem param_disk_recov_lemmaII38_meets {F : ℂ → Fin 3 → ℝ}
    (continuousF : ContinuousOn F (closedBall (0:ℂ) 1))
    (harmonic₁ : ∀ z ∈ ball (0:ℂ) 1, HarmonicAt (fun w => F w 0) z)
    {φ : ℝ × ℝ → ℂ} {s : ℝ} {N : ℕ} (oddN : Odd N)
    (strip : param_disk_minp_strip F φ s (2 * s) (-((N:ℝ) * Real.pi)) ((N:ℝ) * Real.pi))
    {Near : Set ℂ} (nearSphere : Near ⊆ sphere (0:ℂ) 1) (connNear : IsPreconnected Near)
    {a : ℝ} (nearSlab : ∀ z ∈ Near, |F z 0| ≤ a) (ha : a < 7 * s / 4)
    {θη : ℝ} (hθη : θη ∈ Icc (-((N:ℝ) * Real.pi)) ((N:ℝ) * Real.pi))
    (eta : param_disk_recov_escape F Near s (φ (s, θη)))
    {θp ρ' : ℝ} (hθp : θp ∈ Ioo (-((N:ℝ) * Real.pi)) ((N:ℝ) * Real.pi))
    (hρ' : ρ' ∈ Ioc (3 * s / 2) (2 * s)) {S : Set ℂ} {p : ℂ} (connS : IsPreconnected S)
    (startS : φ (ρ', θp) ∈ S) (pS : p ∈ S)
    (reach : S ⊆ {z | z ∈ ball (0:ℂ) 1 ∧ 3 * s / 2 < ‖spatialGraphProjection 0 1 (F z)‖ ∧
      -(7 * s / 4) ≤ F z 0 ∧
      z ∉ φ '' (Icc (3 * s / 2) (2 * s) ×ˢ {-((N:ℝ) * Real.pi), (N:ℝ) * Real.pi})})
    {q : ℂ} (nearQ : q ∈ Near) (ν : Path p q) (inDisk : ∀ t, ν t ∈ closedBall (0:ℂ) 1) :
    ∃ t, F (ν t) 0 ≤ -(3 * s / 2) ∨ ‖spatialGraphProjection 0 1 (F (ν t))‖ = 3 * s / 2 := by
  have spos : 0 < s := strip.pos
  have πpos := Real.pi_pos
  have oddNZ : Odd (N:ℤ) := by
    obtain ⟨m, hm⟩ := oddN
    exact ⟨(m:ℤ), by rw [hm]; push_cast; ring⟩
  have oddM : Odd (-(N:ℤ)) := oddNZ.neg
  have Npos : (0:ℤ) < N := by
    obtain ⟨m, hm⟩ := oddNZ
    omega
  have castM : ((-(N:ℤ) : ℤ) : ℝ) * Real.pi = -((N:ℝ) * Real.pi) := by
    rw [Int.cast_neg, Int.cast_natCast]
    ring
  have castN : ((N:ℤ) : ℝ) * Real.pi = (N:ℝ) * Real.pi := by rw [Int.cast_natCast]
  have NposR : (0:ℝ) < N := by exact_mod_cast Npos
  have Nπpos : 0 < (N:ℝ) * Real.pi := mul_pos NposR πpos
  -- the arcs `σ_{±N}` (T11)
  have cornerD : ∀ θ ∈ Icc (-((N:ℝ) * Real.pi)) ((N:ℝ) * Real.pi), ((2 * s, θ) : ℝ × ℝ) ∈
      Icc s (2 * s) ×ˢ Icc (-((N:ℝ) * Real.pi)) ((N:ℝ) * Real.pi) :=
    fun θ hθ => ⟨⟨by linarith, le_rfl⟩, hθ⟩
  have arcAt : ∀ {k : ℤ}, Odd k → (k:ℝ) * Real.pi ∈ Icc (-((N:ℝ) * Real.pi)) ((N:ℝ) * Real.pi) →
      ∃ σ : Set ℂ, ∃ z ∈ sphere (0:ℂ) 1, param_disk_sep_arc σ (φ (2 * s, (k:ℝ) * Real.pi)) z ∧
        σ ⊆ {q | q ∈ closedBall (0:ℂ) 1 ∧ F q 0 < -(7 * s / 4)} ∧ σ \ {z} ⊆ ball (0:ℂ) 1 := by
    intro k oddK hk
    have value : F (φ (2 * s, (k:ℝ) * Real.pi)) 0 < -(7 * s / 4) := by
      rw [param_disk_minp_strip_coord0 strip (cornerD _ hk)]
      simp only
      rw [param_disk_sep_cos_odd oddK]
      linarith
    exact param_disk_sep_sublevel_arc ((continuous_apply 0).comp_continuousOn continuousF)
      harmonic₁ (strip.disk (cornerD _ hk)) value
  have hM : ((-(N:ℤ) : ℤ) : ℝ) * Real.pi ∈ Icc (-((N:ℝ) * Real.pi)) ((N:ℝ) * Real.pi) := by
    rw [castM]
    exact ⟨le_rfl, by linarith⟩
  have hN : ((N:ℤ) : ℝ) * Real.pi ∈ Icc (-((N:ℝ) * Real.pi)) ((N:ℝ) * Real.pi) := by
    rw [castN]
    exact ⟨by linarith, le_rfl⟩
  obtain ⟨σm, zm, zmS, arcM, levelM, rimM⟩ := arcAt oddM hM
  obtain ⟨σn, zn, znS, arcN, levelN, rimN⟩ := arcAt oddNZ hN
  obtain ⟨κ, W, κsub, outer, absorb, exit⟩ := param_disk_recov_crosscut_of_sigma continuousF
    harmonic₁ strip nearSphere connNear nearSlab ha hθη eta oddM oddNZ (by omega) le_rfl le_rfl
    arcM arcN levelM levelN ⟨zmS, rimM⟩ ⟨znS, rimN⟩
  rw [castM, castN] at κsub outer
  -- the strip pieces of `κ`
  have DSub : {3 * s / 2} ×ˢ uIcc (-((N:ℝ) * Real.pi)) ((N:ℝ) * Real.pi) ∪
      Icc (3 * s / 2) (2 * s) ×ˢ {-((N:ℝ) * Real.pi), (N:ℝ) * Real.pi} ⊆
        Icc s (2 * s) ×ˢ Icc (-((N:ℝ) * Real.pi)) ((N:ℝ) * Real.pi) := by
    rintro x (⟨x1, x2⟩ | ⟨x1, x2⟩)
    · rw [mem_singleton_iff] at x1
      rw [uIcc_of_le (show -((N:ℝ) * Real.pi) ≤ (N:ℝ) * Real.pi by linarith)] at x2
      exact ⟨⟨by linarith, by linarith⟩, x2⟩
    · refine ⟨⟨by linarith [x1.1], x1.2⟩, ?_⟩
      rcases x2 with h | h
      · rw [h]
        exact ⟨le_rfl, by linarith⟩
      · rw [mem_singleton_iff.mp h]
        exact ⟨by linarith, le_rfl⟩
  have θpI : θp ∈ Icc (-((N:ℝ) * Real.pi)) ((N:ℝ) * Real.pi) := ⟨hθp.1.le, hθp.2.le⟩
  obtain ⟨ε, εpos, outerW⟩ := outer θp hθp
  obtain ⟨ρ₀, hρ₀, ρ₀le⟩ : ∃ ρ₀ : ℝ, ρ₀ ∈ Ioo (3 * s / 2) (3 * s / 2 + ε) ∧ ρ₀ ≤ ρ' :=
    ⟨min (3 * s / 2 + ε / 2) ρ',
      ⟨lt_min (by linarith) hρ'.1, (min_le_left _ _).trans_lt (by linarith)⟩, min_le_right _ _⟩
  have radSub : Icc ρ₀ ρ' ×ˢ {θp} ⊆ Icc s (2 * s) ×ˢ Icc (-((N:ℝ) * Real.pi)) ((N:ℝ) * Real.pi) :=
    prod_mono (Icc_subset_Icc (by linarith [hρ₀.1]) hρ'.2) (singleton_subset_iff.mpr θpI)
  have connR : IsPreconnected (φ '' (Icc ρ₀ ρ' ×ˢ {θp})) :=
    param_disk_sep_strip_image_preconnected strip ((convex_Icc _ _).prod (convex_singleton _))
      radSub
  have startR : φ (ρ', θp) ∈ φ '' (Icc ρ₀ ρ' ×ˢ {θp}) :=
    mem_image_of_mem φ ⟨⟨ρ₀le, le_rfl⟩, mem_singleton _⟩
  have connS' : IsPreconnected (φ '' (Icc ρ₀ ρ' ×ˢ {θp}) ∪ S) :=
    connR.union _ startR startS connS
  -- the start value `x₁ (φ (ρ', θ_p)) ≥ -7s/4` propagates along the radial segment
  have startD : ((ρ', θp) : ℝ × ℝ) ∈ Icc s (2 * s) ×ˢ Icc (-((N:ℝ) * Real.pi)) ((N:ℝ) * Real.pi) :=
    radSub ⟨⟨ρ₀le, le_rfl⟩, mem_singleton _⟩
  have startVal : -(7 * s / 4) ≤ ρ' * Real.cos θp := by
    have h := (reach startS).2.2.1
    rw [param_disk_minp_strip_coord0 strip startD] at h
    exact h
  -- no point of `φ (Icc ρ₀ ρ' × {θ_p}) ∪ S` lies on `κ`
  have offS' : Disjoint (φ '' (Icc ρ₀ ρ' ×ˢ {θp}) ∪ S) κ := by
    rw [Set.disjoint_left]
    intro v hv vκ
    have notσ : -(7 * s / 4) ≤ F v 0 → v ∉ σm ∪ σn := by
      rintro hval (vm | vn)
      · linarith [(levelM vm).2]
      · linarith [(levelN vn).2]
    rcases hv with ⟨x, ⟨x1, x2⟩, rfl⟩ | vS
    · rw [mem_singleton_iff] at x2
      have xD := radSub ⟨x1, mem_singleton_iff.mpr x2⟩
      rcases κsub vκ with vσ | vstrip
      · apply notσ _ vσ
        rw [param_disk_minp_strip_coord0 strip xD, x2]
        rcases le_or_gt 0 (Real.cos θp) with hc | hc
        · have := mul_nonneg (by linarith [x1.1, hρ₀.1] : (0:ℝ) ≤ x.1) hc
          linarith
        · have := mul_le_mul_of_nonpos_right x1.2 hc.le
          linarith
      · rw [strip.inj.mem_image_iff DSub xD] at vstrip
        rcases vstrip with ⟨h1, -⟩ | ⟨-, h2⟩
        · rw [mem_singleton_iff] at h1
          linarith [x1.1, hρ₀.1]
        · rcases h2 with h | h
          · rw [x2] at h
            linarith [hθp.1]
          · rw [x2, mem_singleton_iff] at h
            linarith [hθp.2]
    · obtain ⟨vball, vrad, vval, vnot⟩ := reach vS
      rcases κsub vκ with vσ | vstrip
      · exact notσ vval vσ
      · obtain ⟨x, hx, rfl⟩ := vstrip
        rcases hx with ⟨h1, h2⟩ | hrad
        · rw [mem_singleton_iff] at h1
          have xD := DSub (Or.inl ⟨mem_singleton_iff.mpr h1, h2⟩)
          rw [param_disk_minp_strip_radius strip xD, h1] at vrad
          linarith
        · exact vnot ⟨x, hrad, rfl⟩
  have pW : p ∈ W := by
    have subW := absorb _ connS' (union_subset
      (by rintro _ ⟨x, hx, rfl⟩; exact strip.disk (radSub hx)) (fun v hv => (reach hv).1))
      offS' (φ (ρ₀, θp)) (Or.inl (mem_image_of_mem φ ⟨⟨le_rfl, ρ₀le⟩, mem_singleton _⟩))
      (outerW ρ₀ hρ₀)
    exact subW (Or.inr pS)
  obtain ⟨t, ht⟩ := exit _ _ ν inDisk pW nearQ
  refine ⟨t, ?_⟩
  rcases κsub ht with (vm | vn) | ⟨x, hx, hxt⟩
  · left
    linarith [(levelM vm).2]
  · left
    linarith [(levelN vn).2]
  · have xD := DSub hx
    rw [← hxt]
    rcases hx with ⟨h1, -⟩ | ⟨h1, h2⟩
    · right
      rw [param_disk_minp_strip_radius strip xD, mem_singleton_iff.mp h1]
    · left
      rw [param_disk_minp_strip_coord0 strip xD]
      rcases h2 with h | h
      · rw [h, show -((N:ℝ) * Real.pi) = ((-(N:ℤ) : ℤ) : ℝ) * Real.pi from castM.symm,
          param_disk_sep_cos_odd oddM]
        linarith [h1.1]
      · rw [mem_singleton_iff.mp h, show (N:ℝ) * Real.pi = ((N:ℤ) : ℝ) * Real.pi from castN.symm,
          param_disk_sep_cos_odd oddNZ]
        linarith [h1.1]

/-- **Prop 4.6, path form** (the spec's `lemmaII38_recovery_meets_paramDisk`): the reaching set
is the trace of a path. -/
theorem param_disk_recov_lemmaII38_meets_of_joinedIn {F : ℂ → Fin 3 → ℝ}
    (continuousF : ContinuousOn F (closedBall (0:ℂ) 1))
    (harmonic₁ : ∀ z ∈ ball (0:ℂ) 1, HarmonicAt (fun w => F w 0) z)
    {φ : ℝ × ℝ → ℂ} {s : ℝ} {N : ℕ} (oddN : Odd N)
    (strip : param_disk_minp_strip F φ s (2 * s) (-((N:ℝ) * Real.pi)) ((N:ℝ) * Real.pi))
    {Near : Set ℂ} (nearSphere : Near ⊆ sphere (0:ℂ) 1) (connNear : IsPreconnected Near)
    {a : ℝ} (nearSlab : ∀ z ∈ Near, |F z 0| ≤ a) (ha : a < 7 * s / 4)
    {θη : ℝ} (hθη : θη ∈ Icc (-((N:ℝ) * Real.pi)) ((N:ℝ) * Real.pi))
    (eta : param_disk_recov_escape F Near s (φ (s, θη)))
    {θp ρ' : ℝ} (hθp : θp ∈ Ioo (-((N:ℝ) * Real.pi)) ((N:ℝ) * Real.pi))
    (hρ' : ρ' ∈ Ioc (3 * s / 2) (2 * s)) {p : ℂ}
    (reach : JoinedIn {z | z ∈ ball (0:ℂ) 1 ∧ 3 * s / 2 < ‖spatialGraphProjection 0 1 (F z)‖ ∧
      -(7 * s / 4) ≤ F z 0 ∧
      z ∉ φ '' (Icc (3 * s / 2) (2 * s) ×ˢ {-((N:ℝ) * Real.pi), (N:ℝ) * Real.pi})}
      (φ (ρ', θp)) p)
    {q : ℂ} (nearQ : q ∈ Near) (ν : Path p q) (inDisk : ∀ t, ν t ∈ closedBall (0:ℂ) 1) :
    ∃ t, F (ν t) 0 ≤ -(3 * s / 2) ∨ ‖spatialGraphProjection 0 1 (F (ν t))‖ = 3 * s / 2 := by
  obtain ⟨γ, hγ⟩ := reach
  exact param_disk_recov_lemmaII38_meets continuousF harmonic₁ oddN strip nearSphere connNear
    nearSlab ha hθη eta hθp hρ' (isConnected_range γ.continuous).isPreconnected ⟨0, γ.source⟩
    ⟨1, γ.target⟩ (by rintro _ ⟨t, rfl⟩; exact hγ t) nearQ ν inDisk

/-- **The recovery distance (Cor 4.7, CM I l. 1567, 1571–1572).** The glued strip consists of
`φ` on `[s, 2s] × [-Nπ, Nπ]` and a continuation `φc` of some sheets over a radially star-shaped
`A ⊆ [2s, 3s] × [-Nπ, Nπ]` (continuous into the open disk, `Π ∘ F ∘ φc` the polar map, equal to
`φ` at `ρ = 2s`; **not** assumed injective). Every point `p = φc x` (`x ∈ A`) or `p = φ x`
(`x.1 ∈ [7s/4, 2s]`) has Euclidean length distance at least
`min (x.1 - 3s/2) (3s/2 - a) (7s/4 - a)` to the near boundary: every path in the closed disk
from `p` to `Near` has at least that length. With CM's values (`a = r₀ ≤ s`) this is
`≥ s/4 ≥ |Π p| / 12`. -/
theorem param_disk_recov_lemmaII38_distance {F : ℂ → Fin 3 → ℝ}
    (continuousF : ContinuousOn F (closedBall (0:ℂ) 1))
    (harmonic₁ : ∀ z ∈ ball (0:ℂ) 1, HarmonicAt (fun w => F w 0) z)
    {φ : ℝ × ℝ → ℂ} {s : ℝ} {N : ℕ} (oddN : Odd N)
    (strip : param_disk_minp_strip F φ s (2 * s) (-((N:ℝ) * Real.pi)) ((N:ℝ) * Real.pi))
    {Near : Set ℂ} (nearSphere : Near ⊆ sphere (0:ℂ) 1) (connNear : IsPreconnected Near)
    {a : ℝ} (nearSlab : ∀ z ∈ Near, |F z 0| ≤ a)
    {θη : ℝ} (hθη : θη ∈ Icc (-((N:ℝ) * Real.pi)) ((N:ℝ) * Real.pi))
    (eta : param_disk_recov_escape F Near s (φ (s, θη)))
    {φc : ℝ × ℝ → ℂ} {A : Set (ℝ × ℝ)}
    (subA : A ⊆ Icc (2 * s) (3 * s) ×ˢ Icc (-((N:ℝ) * Real.pi)) ((N:ℝ) * Real.pi))
    (radialA : ∀ x ∈ A, ∀ r ∈ Icc (2 * s) x.1, (r, x.2) ∈ A)
    (contA : ContinuousOn φc A) (diskA : MapsTo φc A (ball (0:ℂ) 1))
    (glueA : ∀ x ∈ A, x.1 = 2 * s → φc x = φ x)
    (polarA : ∀ x ∈ A, spatialGraphProjection 0 1 (F (φc x)) = param_disk_minp_polar x)
    {x : ℝ × ℝ} {p : ℂ}
    (hp : (x ∈ A ∧ p = φc x) ∨
      (x ∈ Icc (7 * s / 4) (2 * s) ×ˢ Icc (-((N:ℝ) * Real.pi)) ((N:ℝ) * Real.pi) ∧ p = φ x))
    {q : ℂ} (nearQ : q ∈ Near) (ν : Path p q) (inDisk : ∀ t, ν t ∈ closedBall (0:ℂ) 1) :
    ENNReal.ofReal (min (x.1 - 3 * s / 2) (min (3 * s / 2 - a) (7 * s / 4 - a))) ≤
      eVariationOn (fun t => coordinateToEuclidean (F (ν t))) univ := by
  have spos : 0 < s := strip.pos
  have πpos := Real.pi_pos
  by_cases ha : a < 7 * s / 4
  swap
  · have nonpos : min (x.1 - 3 * s / 2) (min (3 * s / 2 - a) (7 * s / 4 - a)) ≤ 0 := by
      have h1 := min_le_right (3 * s / 2 - a) (7 * s / 4 - a)
      have h2 := min_le_right (x.1 - 3 * s / 2) (min (3 * s / 2 - a) (7 * s / 4 - a))
      linarith [not_lt.mp ha]
    rw [ENNReal.ofReal_of_nonpos nonpos]
    exact zero_le
  have oddNZ : Odd (N:ℤ) := by
    obtain ⟨m, hm⟩ := oddN
    exact ⟨(m:ℤ), by rw [hm]; push_cast; ring⟩
  have cosEnd : ∀ θ, θ = -((N:ℝ) * Real.pi) ∨ θ = (N:ℝ) * Real.pi → Real.cos θ = -1 := by
    rintro θ (h | h)
    · rw [h, Real.cos_neg, show (N:ℝ) * Real.pi = ((N:ℤ) : ℝ) * Real.pi by
        rw [Int.cast_natCast], param_disk_sep_cos_odd oddNZ]
    · rw [h, show (N:ℝ) * Real.pi = ((N:ℤ) : ℝ) * Real.pi by rw [Int.cast_natCast],
        param_disk_sep_cos_odd oddNZ]
  -- the radius and `x₁` of `p`
  have pData : x.1 ∈ Icc (7 * s / 4) (3 * s) ∧
      x.2 ∈ Icc (-((N:ℝ) * Real.pi)) ((N:ℝ) * Real.pi) ∧
      ‖spatialGraphProjection 0 1 (F p)‖ = x.1 ∧ F p 0 = x.1 * Real.cos x.2 := by
    rcases hp with ⟨xA, rfl⟩ | ⟨xD, rfl⟩
    · have xI := subA xA
      have re := congrArg Complex.re (polarA x xA)
      rw [param_disk_minp_projection_re, param_disk_minp_polar_re] at re
      exact ⟨⟨by linarith [xI.1.1], xI.1.2⟩, xI.2,
        by rw [polarA x xA, param_disk_minp_polar_norm (x := x) (by linarith [xI.1.1])], re⟩
    · have xD' : x ∈ Icc s (2 * s) ×ˢ Icc (-((N:ℝ) * Real.pi)) ((N:ℝ) * Real.pi) :=
        ⟨⟨by linarith [xD.1.1], xD.1.2⟩, xD.2⟩
      exact ⟨⟨xD.1.1, by linarith [xD.1.2]⟩, xD.2, param_disk_minp_strip_radius strip xD',
        param_disk_minp_strip_coord0 strip xD'⟩
  obtain ⟨x1, x2, pRad, pVal⟩ := pData
  by_cases low : F p 0 ≤ -(7 * s / 4)
  · -- Case 1: Lemma II.3.8 (3)
    have h := param_disk_sep_lemmaII38_three nearSlab low nearQ ν
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) h
    have := min_le_right (3 * s / 2 - a) (7 * s / 4 - a)
    have := min_le_right (x.1 - 3 * s / 2) (min (3 * s / 2 - a) (7 * s / 4 - a))
    linarith
  have high : -(7 * s / 4) < F p 0 := lt_of_not_ge low
  -- the angle of `p` is interior
  have θint : x.2 ∈ Ioo (-((N:ℝ) * Real.pi)) ((N:ℝ) * Real.pi) := by
    refine ⟨lt_of_le_of_ne x2.1 (fun h => ?_), lt_of_le_of_ne x2.2 (fun h => ?_)⟩
    · rw [pVal, cosEnd x.2 (Or.inl h.symm)] at high
      linarith [x1.1]
    · rw [pVal, cosEnd x.2 (Or.inr h)] at high
      linarith [x1.1]
  have endsAway : ∀ θ ∈ ({-((N:ℝ) * Real.pi), (N:ℝ) * Real.pi} : Set ℝ), x.2 ≠ θ := by
    rintro θ (h | h) hx
    · rw [hx, h] at θint
      exact lt_irrefl _ θint.1
    · rw [hx, mem_singleton_iff.mp h] at θint
      exact lt_irrefl _ θint.2
  -- Prop 4.6 from a reaching set
  have meets : ∃ t, F (ν t) 0 ≤ -(3 * s / 2) ∨
      ‖spatialGraphProjection 0 1 (F (ν t))‖ = 3 * s / 2 := by
    rcases hp with ⟨xA, rfl⟩ | ⟨xD, rfl⟩
    · -- on the continuation: radial set from `ρ = 2s`
      have xI := subA xA
      have segA : Icc (2 * s) x.1 ×ˢ {x.2} ⊆ A := by
        rintro y ⟨y1, y2⟩
        rw [mem_singleton_iff] at y2
        have := radialA x xA y.1 y1
        rw [← y2] at this
        exact this
      have startA : ((2 * s, x.2) : ℝ × ℝ) ∈ A := segA ⟨⟨le_rfl, xI.1.1⟩, mem_singleton _⟩
      have glue2 : φc (2 * s, x.2) = φ (2 * s, x.2) := glueA _ startA rfl
      refine param_disk_recov_lemmaII38_meets continuousF harmonic₁ oddN strip nearSphere
        connNear nearSlab ha hθη eta θint (ρ' := 2 * s) ⟨by linarith, le_rfl⟩
        (S := φc '' (Icc (2 * s) x.1 ×ˢ {x.2}))
        (((convex_Icc _ _).prod (convex_singleton _)).isPreconnected.image φc (contA.mono segA))
        (by rw [← glue2]; exact mem_image_of_mem φc ⟨⟨le_rfl, xI.1.1⟩, mem_singleton _⟩)
        (mem_image_of_mem φc ⟨⟨xI.1.1, le_rfl⟩, mem_singleton _⟩) ?_ nearQ ν inDisk
      rintro _ ⟨y, ⟨y1, y2⟩, rfl⟩
      rw [mem_singleton_iff] at y2
      have yA := segA ⟨y1, mem_singleton_iff.mpr y2⟩
      have yRad : ‖spatialGraphProjection 0 1 (F (φc y))‖ = y.1 := by
        rw [polarA y yA, param_disk_minp_polar_norm (x := y) (by linarith [y1.1])]
      have yVal : F (φc y) 0 = y.1 * Real.cos y.2 := by
        have re := congrArg Complex.re (polarA y yA)
        rw [param_disk_minp_projection_re, param_disk_minp_polar_re] at re
        exact re
      refine ⟨diskA yA, by rw [yRad]; linarith [y1.1], ?_, ?_⟩
      · rw [yVal, y2]
        rcases le_or_gt 0 (Real.cos x.2) with hc | hc
        · have := mul_nonneg (by linarith [y1.1] : (0:ℝ) ≤ y.1) hc
          linarith
        · have := mul_le_mul_of_nonpos_right y1.2 hc.le
          rw [pVal] at high
          linarith
      · rintro ⟨w, ⟨w1, w2⟩, hw⟩
        have wD : w ∈ Icc s (2 * s) ×ˢ Icc (-((N:ℝ) * Real.pi)) ((N:ℝ) * Real.pi) := by
          refine ⟨⟨by linarith [w1.1], w1.2⟩, ?_⟩
          rcases w2 with h | h
          · rw [h]
            exact ⟨le_rfl, by linarith [mul_nonneg (Nat.cast_nonneg N : (0:ℝ) ≤ N) πpos.le]⟩
          · rw [mem_singleton_iff.mp h]
            exact ⟨by linarith [mul_nonneg (Nat.cast_nonneg N : (0:ℝ) ≤ N) πpos.le], le_rfl⟩
        have radEq : ‖spatialGraphProjection 0 1 (F (φ w))‖ =
            ‖spatialGraphProjection 0 1 (F (φc y))‖ := by rw [hw]
        rw [param_disk_minp_strip_radius strip wD, yRad] at radEq
        have y2s : y.1 = 2 * s := le_antisymm (by rw [← radEq]; exact w1.2) y1.1
        have yEq : y = (2 * s, x.2) := Prod.ext y2s y2
        rw [yEq, glue2] at hw
        have same := strip.inj wD (show ((2 * s, x.2) : ℝ × ℝ) ∈
          Icc s (2 * s) ×ˢ Icc (-((N:ℝ) * Real.pi)) ((N:ℝ) * Real.pi) from
          ⟨⟨by linarith, le_rfl⟩, x2⟩) hw
        exact endsAway w.2 w2 (congrArg Prod.snd same).symm
    · -- on the strip itself: the constant reaching set
      have xD' : x ∈ Icc s (2 * s) ×ˢ Icc (-((N:ℝ) * Real.pi)) ((N:ℝ) * Real.pi) :=
        ⟨⟨by linarith [xD.1.1], xD.1.2⟩, xD.2⟩
      refine param_disk_recov_lemmaII38_meets continuousF harmonic₁ oddN strip nearSphere
        connNear nearSlab ha hθη eta θint (ρ' := x.1) ⟨by linarith [xD.1.1], xD.1.2⟩
        (S := {φ x}) isPreconnected_singleton (mem_singleton_iff.mpr rfl) (mem_singleton _)
        ?_ nearQ ν inDisk
      rintro _ rfl
      refine ⟨strip.disk xD', by rw [pRad]; linarith [xD.1.1], high.le, ?_⟩
      rintro ⟨w, ⟨w1, w2⟩, hw⟩
      have wD : w ∈ Icc s (2 * s) ×ˢ Icc (-((N:ℝ) * Real.pi)) ((N:ℝ) * Real.pi) := by
        refine ⟨⟨by linarith [w1.1], w1.2⟩, ?_⟩
        rcases w2 with h | h
        · rw [h]
          exact ⟨le_rfl, by linarith [mul_nonneg (Nat.cast_nonneg N : (0:ℝ) ≤ N) πpos.le]⟩
        · rw [mem_singleton_iff.mp h]
          exact ⟨by linarith [mul_nonneg (Nat.cast_nonneg N : (0:ℝ) ≤ N) πpos.le], le_rfl⟩
      have same := strip.inj wD xD' hw
      exact endsAway w.2 w2 (congrArg Prod.snd same).symm
  obtain ⟨t, ht | ht⟩ := meets
  · -- reached `x₁ ≤ -3s/2`, then the near boundary
    have h := param_disk_sep_length_coord0 (F := F) ν t 1
    rw [ν.target] at h
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) h
    have qa := nearSlab q nearQ
    have := min_le_left (3 * s / 2 - a) (7 * s / 4 - a)
    have := min_le_right (x.1 - 3 * s / 2) (min (3 * s / 2 - a) (7 * s / 4 - a))
    linarith [neg_abs_le (F q 0)]
  · -- reached `|Π| = 3s/2`
    have h := param_disk_sep_length_radius (F := F) ν t 0
    rw [ν.source, pRad, ht] at h
    exact le_trans (ENNReal.ofReal_le_ofReal (min_le_left _ _)) h

/-- **The far-boundary part of Cor 4.7.** If `‖F‖ ≥ R_f` on a set `Far`, every path from `p` to a
point of `Far` has Euclidean length `≥ R_f - ‖F p‖`. -/
theorem param_disk_recov_far_length {F : ℂ → Fin 3 → ℝ} {Far : Set ℂ} {Rf : ℝ}
    (farBig : ∀ z ∈ Far, Rf ≤ ‖coordinateToEuclidean (F z)‖) {p q : ℂ} (farQ : q ∈ Far)
    (ν : Path p q) :
    ENNReal.ofReal (Rf - ‖coordinateToEuclidean (F p)‖) ≤
      eVariationOn (fun t => coordinateToEuclidean (F (ν t))) univ := by
  have h : ENNReal.ofReal (‖coordinateToEuclidean (F (ν 1))‖ -
      ‖coordinateToEuclidean (F (ν 0))‖) ≤
        eVariationOn (fun t => coordinateToEuclidean (F (ν t))) univ :=
    param_disk_sep_length_ge (F := F) (g := fun v => ‖coordinateToEuclidean v‖) ν
      (fun v w => by
        rw [dist_eq_norm]
        exact norm_sub_norm_le _ _) 0 1
  rw [ν.source, ν.target] at h
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) h
  linarith [farBig q farQ]

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.param_disk_recov_radial_join
#print axioms TwoAxisHelicoid.param_disk_recov_crosscut_of_sigma
#print axioms TwoAxisHelicoid.param_disk_recov_lemmaII38_one
#print axioms TwoAxisHelicoid.param_disk_recov_lemmaII38_meets
#print axioms TwoAxisHelicoid.param_disk_recov_lemmaII38_meets_of_joinedIn
#print axioms TwoAxisHelicoid.param_disk_recov_lemmaII38_distance
#print axioms TwoAxisHelicoid.param_disk_recov_far_length
