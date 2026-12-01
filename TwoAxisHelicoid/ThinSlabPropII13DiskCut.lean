import TwoAxisHelicoid.ThinSlabPropII13DiskBase

/-!
# Thin-slab CM IV Prop II.1.3 parameterized disk crosscut theorem

Splits the generic outer disk `base.D = Σ_{y, R_out}` along any radial-ray + core crosscut
at angles `(t₁, t₂)`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Metric Matrix Topology Filter Function InnerProductSpace Manifold
open scoped Matrix RealInnerProductSpace ContDiff Manifold ENNReal

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-! ## 3. Parameterized crosscut theorem at any `(t₁, t₂)` -/

/-- Splits `base.D` along a simple crosscut made of the radial ray `g.Ψ(·, t₁)`, a core arc in
`Σ_{y, 2 * s}`, and the radial ray `ds.Ψ₂(·, t₂)`, returning open connected disjoint sets
`W_bot, W_top ⊆ base.D` together with their exact boundary arcs and radial-ray membership. -/
theorem thinSlab_disk_cut_at_angles
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    {d : ThinSlabVerticalDisk M Y V r β₀}
    {y : M} {s R_loc : ℝ} {N : ℕ} {ε C₁ C₂ C₃ : ℝ}
    (hp : ThinSlabPairIII11 d C₁ 8 y s)
    (_hN : 24 ≤ N) (_hε_pos : 0 < ε) (_hε_milli : ε ≤ 1 / 1000)
    (hC₂ : 8 ≤ C₂) (hscale : 8 * C₂ * thinSlabPropII13C0 * s < R_loc)
    {g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃}
    {ds : ThinSlabDoubleSpiralData d g}
    (base : ThinSlabDiskBaseData d g ds)
    {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Ioo (g.α + Real.pi) (g.α + 2 * Real.pi * (N : ℝ) - Real.pi))
    (ht₂ : t₂ ∈ Ioo (ds.α₂ + Real.pi / 2) (ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi / 2)) :
    let Core := thinSlabExtrinsicBallComponent Y V y (2 * s)
    let Ray₁ := (fun ρ => g.Ψ ((Real.log ρ : ℂ) + (t₁ : ℂ) * I)) '' Icc ((4 / 5 : ℝ) * s) (base.rStar₁ t₁)
    let Ray₂ := (fun ρ => ds.Ψ₂ ((Real.log ρ : ℂ) + (t₂ : ℂ) * I)) '' Icc ((4 / 5 : ℝ) * s) (base.rStar₂ t₂)
    ∃ (W_bot W_top : Set M) (C_bot C_top : Set (sphere (0 : ℂ) 1)),
      IsOpen W_bot ∧ IsConnected W_bot ∧ W_bot ⊆ base.D ∧
      IsOpen W_top ∧ IsConnected W_top ∧ W_top ⊆ base.D ∧
      Disjoint W_bot W_top ∧
      IsPreconnected C_bot ∧ IsPreconnected C_top ∧
      Disjoint C_bot (base.τ₁ '' Icc (g.α + Real.pi) (g.α + 2 * Real.pi * (N : ℝ) - Real.pi) ∪
                      base.τ₂ '' Icc (ds.α₂ + Real.pi / 2) (ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi / 2)) ∧
      Disjoint C_top (base.τ₁ '' Icc (g.α + Real.pi) (g.α + 2 * Real.pi * (N : ℝ) - Real.pi) ∪
                      base.τ₂ '' Icc (ds.α₂ + Real.pi / 2) (ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi / 2)) ∧
      (base.τ₁ '' Icc (g.α + Real.pi) (g.α + 2 * Real.pi * (N : ℝ) - Real.pi) ∪
       base.τ₂ '' Icc (ds.α₂ + Real.pi / 2) (ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi / 2) ∪
       C_bot ∪ C_top = univ) ∧
      (∀ z ∈ C_bot, base.F_mid z < 0) ∧ (∀ z ∈ C_top, 0 < base.F_mid z) ∧
      base.τ₁ (g.α + 2 * Real.pi * (N : ℝ) - Real.pi) ∈ closure C_bot ∧
      base.τ₂ (ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi / 2) ∈ closure C_bot ∧
      base.τ₁ (g.α + Real.pi) ∈ closure C_top ∧
      base.τ₂ (ds.α₂ + Real.pi / 2) ∈ closure C_top ∧
      (base.D \ (Ray₁ ∪ Core ∪ Ray₂) ⊆ W_bot ∪ W_top) ∧
      (frontier W_bot ⊆ Ray₁ ∪ Core ∪ Ray₂ ∪
        (fun z => (base.eC z).1) '' (base.τ₁ '' Icc t₁ (g.α + 2 * Real.pi * (N : ℝ) - Real.pi) ∪
          C_bot ∪ base.τ₂ '' Icc t₂ (ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi / 2))) ∧
      (frontier W_top ⊆ Ray₁ ∪ Core ∪ Ray₂ ∪
        (fun z => (base.eC z).1) '' (base.τ₁ '' Icc (g.α + Real.pi) t₁ ∪
          C_top ∪ base.τ₂ '' Icc (ds.α₂ + Real.pi / 2) t₂)) ∧
      (∀ z ∈ base.τ₁ '' Ico (g.α + Real.pi) t₁ ∪ C_top ∪ base.τ₂ '' Ico (ds.α₂ + Real.pi / 2) t₂,
        (base.eC z).1 ∉ closure W_bot) ∧
      (∀ z ∈ base.τ₁ '' Ioc t₁ (g.α + 2 * Real.pi * (N : ℝ) - Real.pi) ∪ C_bot ∪
             base.τ₂ '' Ioc t₂ (ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi / 2),
        (base.eC z).1 ∉ closure W_top) := by
  intro Core Ray₁ Ray₂
  have hs_pos : 0 < s := hp.s_pos
  have hC₂_pos : 0 < C₂ := by linarith only [hC₂]
  have hs_out : 100 * s < R_loc / (2 * C₂) := by
    have h1 : 8 * C₂ * 100 * s ≤ 8 * C₂ * thinSlabPropII13C0 * s :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left thinSlabPropII13C0_ge_100 (by positivity)) hs_pos.le
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₂)]
    nlinarith only [h1.trans_lt hscale, hC₂_pos, hs_pos]
  have hs_out4 : 50 * s < R_loc / (4 * C₂) := by
    linarith only [hs_out, show R_loc / (2 * C₂) = 2 * (R_loc / (4 * C₂)) by ring]
  have hR_out_gt48 : 48 * s < base.R_out := by linarith only [base.R_out_mem.1, hs_out4, hs_pos]
  let θ₁_a := g.α + Real.pi; let θ₁_b := g.α + 2 * Real.pi * (N : ℝ) - Real.pi
  let θ₂_a := ds.α₂ + Real.pi / 2; let θ₂_b := ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi / 2
  have ht₁_cc : t₁ ∈ Icc θ₁_a θ₁_b := Ioo_subset_Icc_self ht₁
  have ht₂_cc : t₂ ∈ Icc θ₂_a θ₂_b := Ioo_subset_Icc_self ht₂
  have hrs₁ := base.rStar₁_spec t₁ ht₁_cc
  have hrs₂ := base.rStar₂_spec t₂ ht₂_cc
  -- Pull `Core` and the two rays into `closedBall (0 : ℂ) 1` via `base.H_D.symm`.
  have hCore_sub_D : Core ⊆ base.D := by
    rw [base.D_eq]
    exact connectedComponentIn_mono y (inter_subset_inter_right V
      (preimage_mono (ball_subset_ball (by linarith only [hR_out_gt48, hs_pos]))))
  let instLC : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace ℂ M
  have hCore_open : IsOpen Core :=
    (d.openV.inter ((coordinateToEuclidean.continuous.comp d.closedEmbedding.continuous).isOpen_preimage _
      isOpen_ball)).connectedComponentIn
  let embD : closedBall (0 : ℂ) 1 → M := fun z => (base.H_D z).1
  -- Open homeomorphism from `ball 0 1` to `base.D` via `H_D`.
  let U_core : Set ℂ := Subtype.val '' (base.H_D.symm '' {x : closure base.D | x.1 ∈ Core})
  have hU_core_sub : U_core ⊆ ball (0 : ℂ) 1 := by
    rintro _ ⟨z, ⟨x, hx, rfl⟩, rfl⟩
    exact (base.H_D_ball (base.H_D.symm x)).mpr (by simpa using hCore_sub_D hx)
  have hU_core_open : IsOpen U_core := by
    have h1 : IsOpen {x : closure base.D | x.1 ∈ Core} := hCore_open.preimage continuous_subtype_val
    have h2 : IsOpen (base.H_D.symm '' {x : closure base.D | x.1 ∈ Core}) :=
      base.H_D.symm.isOpenMap _ h1
    rw [isOpen_induced_iff] at h2
    obtain ⟨W, hW_open, hW_eq⟩ := h2
    have hEq : U_core = W ∩ ball (0 : ℂ) 1 := by
      ext z; constructor
      · rintro ⟨w, hw, rfl⟩
        have hzW : w.1 ∈ W := by
          have : w ∈ Subtype.val ⁻¹' W := hW_eq.symm ▸ hw
          exact this
        exact ⟨hzW, hU_core_sub ⟨w, hw, rfl⟩⟩
      · rintro ⟨hzW, hzB⟩
        exact ⟨⟨z, ball_subset_closedBall hzB⟩, hW_eq ▸ hzW, rfl⟩
    rw [hEq]; exact hW_open.inter isOpen_ball
  have hU_core_conn : IsPreconnected U_core := by
    have hconnM : IsPreconnected Core := isPreconnected_connectedComponentIn
    have hconnCl : IsPreconnected {x : closure base.D | x.1 ∈ Core} := by
      have hEq : {x : closure base.D | x.1 ∈ Core} =
          (fun x : closure base.D => x.1) ⁻¹' Core := rfl
      refine (IsInducing.subtypeVal.isPreconnected_image (s := {x : closure base.D | x.1 ∈ Core})).mp ?_
      have him : Subtype.val '' {x : closure base.D | x.1 ∈ Core} = Core := by
        ext q; constructor
        · rintro ⟨x, hx, rfl⟩; exact hx
        · intro hq; exact ⟨⟨q, subset_closure (hCore_sub_D hq)⟩, hq, rfl⟩
      rw [him]; exact hconnM
    exact (hconnCl.image base.H_D.symm base.H_D.symm.continuous.continuousOn).image Subtype.val
      continuous_subtype_val.continuousOn
  -- Build `R₁, R₂ : [0, 1] → ℂ` inside `closedBall 0 1`.
  have hR1_cl : ∀ u ∈ Icc (0 : ℝ) 1,
      g.Ψ ((Real.log ((1 - u) * base.rStar₁ t₁ + u * ((4 / 5 : ℝ) * s)) : ℂ) + (t₁ : ℂ) * I) ∈ closure base.D := by
    intro u hu
    by_cases hu0 : u = 0
    · subst hu0; simp only [sub_zero, one_mul, zero_mul, add_zero]; exact frontier_subset_closure (base.g_end_fr t₁ ht₁_cc)
    · have hu_pos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hu0)
      exact subset_closure (base.g_ray_in_D t₁ ht₁_cc _
        ⟨by nlinarith only [hrs₁.1.1, hu.1, hu.2], by nlinarith only [hrs₁.1.1, hu_pos, hu.2]⟩)
  have hR2_cl : ∀ u ∈ Icc (0 : ℝ) 1,
      ds.Ψ₂ ((Real.log ((1 - u) * ((4 / 5 : ℝ) * s) + u * base.rStar₂ t₂) : ℂ) + (t₂ : ℂ) * I) ∈ closure base.D := by
    intro u hu
    by_cases hu1 : u = 1
    · subst hu1; simp only [sub_self, zero_mul, one_mul, zero_add]; exact frontier_subset_closure (base.Ψ₂_end_fr t₂ ht₂_cc)
    · have hu_lt : u < 1 := lt_of_le_of_ne hu.2 hu1
      exact subset_closure (base.Ψ₂_ray_in_D t₂ ht₂_cc _
        ⟨by nlinarith only [hrs₂.1.1, hu.1, hu.2], by nlinarith only [hrs₂.1.1, hu.1, hu_lt]⟩)
  let R₁ : ℝ → ℂ := fun u =>
    if hu : u ∈ Icc (0 : ℝ) 1 then
      (base.H_D.symm ⟨g.Ψ ((Real.log ((1 - u) * base.rStar₁ t₁ + u * ((4 / 5 : ℝ) * s)) : ℂ) + (t₁ : ℂ) * I), hR1_cl u hu⟩).1
    else 0
  let R₂ : ℝ → ℂ := fun u =>
    if hu : u ∈ Icc (0 : ℝ) 1 then
      (base.H_D.symm ⟨ds.Ψ₂ ((Real.log ((1 - u) * ((4 / 5 : ℝ) * s) + u * base.rStar₂ t₂) : ℂ) + (t₂ : ℂ) * I), hR2_cl u hu⟩).1
    else 0
  have hR_pos : 0 < R_loc := by
    have h := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₂)).mp hs_out
    nlinarith only [h, hs_pos, hC₂_pos]
  have hR3_lt2 : R_loc / (3 * C₂) < R_loc / (2 * C₂) := by
    have hpos : 0 < R_loc / C₂ := div_pos hR_pos hC₂_pos
    have h1 : R_loc / (3 * C₂) = (1 / 3 : ℝ) * (R_loc / C₂) := by ring
    have h2 : R_loc / (2 * C₂) = (1 / 2 : ℝ) * (R_loc / C₂) := by ring
    linarith only [hpos, h1, h2]
  have hR₁_cont : ContinuousOn R₁ (Icc 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let f : Icc (0 : ℝ) 1 → closure base.D := fun x =>
      ⟨g.Ψ ((Real.log ((1 - x.1) * base.rStar₁ t₁ + x.1 * ((4 / 5 : ℝ) * s)) : ℂ) + (t₁ : ℂ) * I), hR1_cl x.1 x.2⟩
    have hf : Continuous f := Continuous.subtype_mk (by
      have hc : ContinuousOn (fun u : ℝ => g.Ψ ((Real.log ((1 - u) * base.rStar₁ t₁ + u * ((4 / 5 : ℝ) * s)) : ℂ) + (t₁ : ℂ) * I)) (Icc 0 1) :=
        ds.mg_norm.continuous.comp (fun u hu => by
          have hρp : 0 < (1 - u) * base.rStar₁ t₁ + u * ((4 / 5 : ℝ) * s) := by nlinarith only [hrs₁.1.1, hu.1, hu.2, hs_pos]
          have hlin : Continuous (fun v : ℝ => (1 - v) * base.rStar₁ t₁ + v * ((4 / 5 : ℝ) * s)) := by fun_prop
          have hlogc : ContinuousAt (fun v : ℝ => Real.log ((1 - v) * base.rStar₁ t₁ + v * ((4 / 5 : ℝ) * s))) u :=
            (Real.continuousAt_log hρp.ne').comp (f := fun v => (1 - v) * base.rStar₁ t₁ + v * ((4 / 5 : ℝ) * s)) hlin.continuousAt
          exact ((Complex.continuous_ofReal.continuousAt.comp hlogc).add continuousAt_const).continuousWithinAt)
          (fun u hu => by
            have hρ_lo : (4 / 5 : ℝ) * s ≤ (1 - u) * base.rStar₁ t₁ + u * ((4 / 5 : ℝ) * s) := by nlinarith only [hrs₁.1.1, hu.1, hu.2]
            have hρ_hi : (1 - u) * base.rStar₁ t₁ + u * ((4 / 5 : ℝ) * s) ≤ base.rStar₁ t₁ := by nlinarith only [hrs₁.1.1, hu.1, hu.2]
            exact ⟨by simp; exact Real.log_lt_log (by positivity) (by linarith only [hρ_lo, hs_pos]),
                   by simp; exact Real.log_lt_log (by linarith only [hρ_lo, hs_pos]) (hρ_hi.trans_lt (hrs₁.2.1.trans hR3_lt2)),
                   by simp; linarith only [ht₁.1, Real.pi_pos],
                   by simp; linarith only [ht₁.2, Real.pi_pos]⟩)
      exact continuousOn_iff_continuous_domRestrict.mp hc) _
    exact (continuous_subtype_val.comp (base.H_D.symm.continuous.comp hf)).congr fun x => by
      change (base.H_D.symm (f x)).1 = R₁ x.1
      simp only [R₁, f, x.2, ↓reduceDIte]
  have hR₂_cont : ContinuousOn R₂ (Icc 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let f : Icc (0 : ℝ) 1 → closure base.D := fun x =>
      ⟨ds.Ψ₂ ((Real.log ((1 - x.1) * ((4 / 5 : ℝ) * s) + x.1 * base.rStar₂ t₂) : ℂ) + (t₂ : ℂ) * I), hR2_cl x.1 x.2⟩
    have hf : Continuous f := Continuous.subtype_mk (by
      have hc : ContinuousOn (fun u : ℝ => ds.Ψ₂ ((Real.log ((1 - u) * ((4 / 5 : ℝ) * s) + u * base.rStar₂ t₂) : ℂ) + (t₂ : ℂ) * I)) (Icc 0 1) :=
        ds.mg₂.continuous.comp (fun u hu => by
          have hρp : 0 < (1 - u) * ((4 / 5 : ℝ) * s) + u * base.rStar₂ t₂ := by nlinarith only [hrs₂.1.1, hu.1, hu.2, hs_pos]
          have hlin : Continuous (fun v : ℝ => (1 - v) * ((4 / 5 : ℝ) * s) + v * base.rStar₂ t₂) := by fun_prop
          have hlogc : ContinuousAt (fun v : ℝ => Real.log ((1 - v) * ((4 / 5 : ℝ) * s) + v * base.rStar₂ t₂)) u :=
            (Real.continuousAt_log hρp.ne').comp (f := fun v => (1 - v) * ((4 / 5 : ℝ) * s) + v * base.rStar₂ t₂) hlin.continuousAt
          exact ((Complex.continuous_ofReal.continuousAt.comp hlogc).add continuousAt_const).continuousWithinAt)
          (fun u hu => by
            have hρ_lo : (4 / 5 : ℝ) * s ≤ (1 - u) * ((4 / 5 : ℝ) * s) + u * base.rStar₂ t₂ := by nlinarith only [hrs₂.1.1, hu.1, hu.2]
            have hρ_hi : (1 - u) * ((4 / 5 : ℝ) * s) + u * base.rStar₂ t₂ ≤ base.rStar₂ t₂ := by nlinarith only [hrs₂.1.1, hu.1, hu.2]
            exact ⟨by simp; exact Real.log_lt_log (by positivity) (by linarith only [hρ_lo, hs_pos]),
                   by simp; exact Real.log_lt_log (by linarith only [hρ_lo, hs_pos]) (hρ_hi.trans_lt (hrs₂.2.1.trans (by linarith only [hs_pos]))),
                   by simp; linarith only [ht₂.1, Real.pi_pos],
                   by simp; linarith only [ht₂.2, Real.pi_pos]⟩)
      exact continuousOn_iff_continuous_domRestrict.mp hc) _
    exact (continuous_subtype_val.comp (base.H_D.symm.continuous.comp hf)).congr fun x => by
      change (base.H_D.symm (f x)).1 = R₂ x.1
      simp only [R₂, f, x.2, ↓reduceDIte]
  have hR₁_dom : ∀ u ∈ Icc (0 : ℝ) 1,
      (Real.log ((1 - u) * base.rStar₁ t₁ + u * ((4 / 5 : ℝ) * s)) : ℂ) + (t₁ : ℂ) * I ∈
        almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N := fun u hu => by
    have hρ_lo : (4 / 5 : ℝ) * s ≤ (1 - u) * base.rStar₁ t₁ + u * ((4 / 5 : ℝ) * s) := by nlinarith only [hrs₁.1.1, hu.1, hu.2]
    have hρ_hi : (1 - u) * base.rStar₁ t₁ + u * ((4 / 5 : ℝ) * s) ≤ base.rStar₁ t₁ := by nlinarith only [hrs₁.1.1, hu.1, hu.2]
    exact ⟨by simp; exact Real.log_lt_log (by positivity) (by linarith only [hρ_lo, hs_pos]),
           by simp; exact Real.log_lt_log (by linarith only [hρ_lo, hs_pos]) (hρ_hi.trans_lt (hrs₁.2.1.trans hR3_lt2)),
           by simp; linarith only [ht₁.1, Real.pi_pos],
           by simp; linarith only [ht₁.2, Real.pi_pos]⟩
  have hR₂_dom : ∀ u ∈ Icc (0 : ℝ) 1,
      (Real.log ((1 - u) * ((4 / 5 : ℝ) * s) + u * base.rStar₂ t₂) : ℂ) + (t₂ : ℂ) * I ∈
        almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) ds.α₂ (N - 2) := fun u hu => by
    have hρ_lo : (4 / 5 : ℝ) * s ≤ (1 - u) * ((4 / 5 : ℝ) * s) + u * base.rStar₂ t₂ := by nlinarith only [hrs₂.1.1, hu.1, hu.2]
    have hρ_hi : (1 - u) * ((4 / 5 : ℝ) * s) + u * base.rStar₂ t₂ ≤ base.rStar₂ t₂ := by nlinarith only [hrs₂.1.1, hu.1, hu.2]
    exact ⟨by simp; exact Real.log_lt_log (by positivity) (by linarith only [hρ_lo, hs_pos]),
           by simp; exact Real.log_lt_log (by linarith only [hρ_lo, hs_pos]) (hρ_hi.trans_lt (hrs₂.2.1.trans (by linarith only [hs_pos]))),
           by simp; linarith only [ht₂.1, Real.pi_pos],
           by simp; linarith only [ht₂.2, Real.pi_pos]⟩
  have hR₁_inj : InjOn R₁ (Icc 0 1) := fun a ha b hb hEq => by
    simp only [R₁, ha, hb, ↓reduceDIte] at hEq
    have hM : g.Ψ ((Real.log ((1 - a) * base.rStar₁ t₁ + a * ((4 / 5 : ℝ) * s)) : ℂ) + (t₁ : ℂ) * I) =
        g.Ψ ((Real.log ((1 - b) * base.rStar₁ t₁ + b * ((4 / 5 : ℝ) * s)) : ℂ) + (t₁ : ℂ) * I) :=
      congrArg Subtype.val (base.H_D.symm.injective (Subtype.ext hEq))
    have hlog := congrArg Complex.re (g.injOn (hR₁_dom a ha) (hR₁_dom b hb) hM)
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero] at hlog
    have hr_eq := Real.log_injOn_pos
      (show (0 : ℝ) < (1 - a) * base.rStar₁ t₁ + a * ((4 / 5 : ℝ) * s) by nlinarith only [hrs₁.1.1, ha.1, ha.2, hs_pos])
      (show (0 : ℝ) < (1 - b) * base.rStar₁ t₁ + b * ((4 / 5 : ℝ) * s) by nlinarith only [hrs₁.1.1, hb.1, hb.2, hs_pos]) hlog
    nlinarith only [hr_eq, hrs₁.1.1]
  have hR₂_inj : InjOn R₂ (Icc 0 1) := fun a ha b hb hEq => by
    simp only [R₂, ha, hb, ↓reduceDIte] at hEq
    have hM : ds.Ψ₂ ((Real.log ((1 - a) * ((4 / 5 : ℝ) * s) + a * base.rStar₂ t₂) : ℂ) + (t₂ : ℂ) * I) =
        ds.Ψ₂ ((Real.log ((1 - b) * ((4 / 5 : ℝ) * s) + b * base.rStar₂ t₂) : ℂ) + (t₂ : ℂ) * I) :=
      congrArg Subtype.val (base.H_D.symm.injective (Subtype.ext hEq))
    have hlog := congrArg Complex.re (ds.injOn₂ (hR₂_dom a ha) (hR₂_dom b hb) hM)
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero] at hlog
    have hr_eq := Real.log_injOn_pos
      (show (0 : ℝ) < (1 - a) * ((4 / 5 : ℝ) * s) + a * base.rStar₂ t₂ by nlinarith only [hrs₂.1.1, ha.1, ha.2, hs_pos])
      (show (0 : ℝ) < (1 - b) * ((4 / 5 : ℝ) * s) + b * base.rStar₂ t₂ by nlinarith only [hrs₂.1.1, hb.1, hb.2, hs_pos]) hlog
    nlinarith only [hr_eq, hrs₂.1.1]
  have hR_disj : Disjoint (R₁ '' Icc 0 1) (R₂ '' Icc 0 1) := by
    rw [disjoint_left]; rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hEq⟩
    simp only [R₁, R₂, ha, hb, ↓reduceDIte] at hEq
    have hM := congrArg Subtype.val (base.H_D.symm.injective (Subtype.ext hEq))
    exact disjoint_left.mp ds.disjoint_graphs ⟨_, hR₁_dom a ha, rfl⟩ ⟨_, hR₂_dom b hb, hM⟩
  have hR₁_0 : R₁ 0 = (base.τ₁ t₁).1 := by
    simp only [R₁, left_mem_Icc.mpr zero_le_one, ↓reduceDIte, sub_zero, one_mul, zero_mul, add_zero]
    have h1 : (⟨g.Ψ ((Real.log (base.rStar₁ t₁) : ℂ) + (t₁ : ℂ) * I), frontier_subset_closure (base.g_end_fr t₁ ht₁_cc)⟩ : closure base.D) =
        base.H_D ⟨(base.τ₁ t₁).1, sphere_subset_closedBall (base.τ₁ t₁).2⟩ :=
      Subtype.ext (by rw [← base.eC_val, base.τ₁_eq t₁ ht₁_cc])
    simp only [h1, Homeomorph.symm_apply_apply]
  have hR₂_1 : R₂ 1 = (base.τ₂ t₂).1 := by
    simp only [R₂, right_mem_Icc.mpr zero_le_one, ↓reduceDIte, sub_self, zero_mul, one_mul, zero_add]
    have h1 : (⟨ds.Ψ₂ ((Real.log (base.rStar₂ t₂) : ℂ) + (t₂ : ℂ) * I), frontier_subset_closure (base.Ψ₂_end_fr t₂ ht₂_cc)⟩ : closure base.D) =
        base.H_D ⟨(base.τ₂ t₂).1, sphere_subset_closedBall (base.τ₂ t₂).2⟩ :=
      Subtype.ext (by rw [← base.eC_val, base.τ₂_eq t₂ ht₂_cc])
    simp only [h1, Homeomorph.symm_apply_apply]
  have hR₁_1 : R₁ 1 ∈ U_core := by
    simp only [R₁, right_mem_Icc.mpr zero_le_one, ↓reduceDIte, sub_self, zero_mul, one_mul, zero_add]
    exact ⟨_, ⟨_, ds.g_in_B2s t₁ ⟨by linarith only [ht₁.1, Real.pi_pos],
      by linarith only [ht₁.2, Real.pi_pos]⟩, rfl⟩, rfl⟩
  have hR₂_0 : R₂ 0 ∈ U_core := by
    simp only [R₂, left_mem_Icc.mpr zero_le_one, ↓reduceDIte, sub_zero, one_mul, zero_mul, add_zero]
    exact ⟨_, ⟨_, ds.Ψ₂_in_B2s t₂ ⟨by linarith only [ht₂.1, Real.pi_pos],
      by linarith only [ht₂.2, Real.pi_pos]⟩, rfl⟩, rfl⟩
  have hR₁_int : ∀ u ∈ Ioc (0 : ℝ) 1, R₁ u ∈ ball (0 : ℂ) 1 := fun u hu => by
    simp only [R₁, Ioc_subset_Icc_self hu, ↓reduceDIte]
    exact (base.H_D_ball _).mpr (by
      rw [Homeomorph.apply_symm_apply]
      exact base.g_ray_in_D t₁ ht₁_cc _
        ⟨by nlinarith only [hrs₁.1.1, hu.1, hu.2], by nlinarith only [hrs₁.1.1, hu.1, hu.2]⟩)
  have hR₂_int : ∀ u ∈ Ico (0 : ℝ) 1, R₂ u ∈ ball (0 : ℂ) 1 := fun u hu => by
    simp only [R₂, Ico_subset_Icc_self hu, ↓reduceDIte]
    exact (base.H_D_ball _).mpr (by
      rw [Homeomorph.apply_symm_apply]
      exact base.Ψ₂_ray_in_D t₂ ht₂_cc _
        ⟨by nlinarith only [hrs₂.1.1, hu.1, hu.2], by nlinarith only [hrs₂.1.1, hu.1, hu.2]⟩)
  -- Build simple crosscut `β` via `thinSlab_disk_two_rays_crosscut`, then split via `thinSlab_disk_two_arcs_crosscut_split`!
  have hcm₁ : (base.τ₁ t₁).1 = circleMap 0 1 (Complex.arg (base.τ₁ t₁).1) := by
    have hpol := Complex.norm_mul_exp_arg_mul_I (base.τ₁ t₁).1
    rw [mem_sphere_zero_iff_norm.mp (base.τ₁ t₁).2, ofReal_one, one_mul] at hpol
    simpa [circleMap] using hpol.symm
  have hcm₂ : (base.τ₂ t₂).1 = circleMap 0 1 (Complex.arg (base.τ₂ t₂).1) := by
    have hpol := Complex.norm_mul_exp_arg_mul_I (base.τ₂ t₂).1
    rw [mem_sphere_zero_iff_norm.mp (base.τ₂ t₂).2, ofReal_one, one_mul] at hpol
    simpa [circleMap] using hpol.symm
  obtain ⟨β, hβ_cont, hβ_inj, hβ0', hβ1', hβ_int, hβ_sub⟩ :=
    thinSlab_disk_two_rays_crosscut hU_core_open hU_core_conn hU_core_sub
      hR₁_cont hR₁_inj (hR₁_0.trans hcm₁) hR₁_int hR₁_1
      hR₂_cont hR₂_inj (hR₂_1.trans hcm₂) hR₂_int hR₂_0 hR_disj
  have hβ0 : β 0 = (base.τ₁ t₁).1 := hβ0'.trans hcm₁.symm
  have hβ1 : β 1 = (base.τ₂ t₂).1 := hβ1'.trans hcm₂.symm
  obtain ⟨U_bot, U_top, C_bot, C_top, hUb_open, hUb_conn, hUt_open, hUt_conn,
    hU_disj, hU_union, hCb_conn, hCt_conn, hCb_disj, hCt_disj, hcov_sph,
    hCb_neg, hCt_pos, hCb1, hCb2, hCt1, hCt2, hfr_Ub, hfr_Ut, hnot_Ub, hnot_Ut⟩ :=
    thinSlab_disk_two_arcs_crosscut_split ht₁ ht₂ base.τ₁_cont base.τ₁_inj base.τ₂_cont base.τ₂_inj
      base.τ_disj base.F_mid_cont base.F_mid_pos₁ base.F_mid_pos₂ base.F_mid_neg₁ base.F_mid_neg₂
      base.F_mid_zero hβ_cont hβ_inj hβ0 hβ1 hβ_int
  -- Push `U_bot, U_top` into `M` via `base.H_D`!
  let W_bot : Set M := Subtype.val '' (base.H_D '' {z : closedBall (0 : ℂ) 1 | z.1 ∈ U_bot})
  let W_top : Set M := Subtype.val '' (base.H_D '' {z : closedBall (0 : ℂ) 1 | z.1 ∈ U_top})
  have hUb_sub_ball : U_bot ⊆ ball (0 : ℂ) 1 := fun z hz => (hU_union ▸ Or.inl hz : z ∈ ball 0 1 \ β '' Icc 0 1).1
  have hUt_sub_ball : U_top ⊆ ball (0 : ℂ) 1 := fun z hz => (hU_union ▸ Or.inr hz : z ∈ ball 0 1 \ β '' Icc 0 1).1
  have hpush_props : ∀ {U : Set ℂ}, IsOpen U → IsConnected U → U ⊆ ball (0 : ℂ) 1 →
      let W := Subtype.val '' (base.H_D '' {z : closedBall (0 : ℂ) 1 | z.1 ∈ U})
      IsOpen W ∧ IsConnected W ∧ W ⊆ base.D ∧
      closure W = Subtype.val '' (base.H_D '' {z : closedBall (0 : ℂ) 1 | z.1 ∈ closure U}) ∧
      frontier W = Subtype.val '' (base.H_D '' {z : closedBall (0 : ℂ) 1 | z.1 ∈ frontier U}) := by
    intro U hUo hUc hUsub W
    have hW_sub : W ⊆ base.D := by rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact (base.H_D_ball z).mp (hUsub hz)
    have hU_sub_set : IsOpen {z : closedBall (0 : ℂ) 1 | z.1 ∈ U} := hUo.preimage continuous_subtype_val
    have hW_open : IsOpen W := by
      have h1 : IsOpen (base.H_D '' {z : closedBall (0 : ℂ) 1 | z.1 ∈ U}) := base.H_D.isOpenMap _ hU_sub_set
      rw [isOpen_induced_iff] at h1
      obtain ⟨O, hOo, hOeq⟩ := h1
      have hEq : W = O ∩ base.D := by
        ext q; constructor
        · rintro ⟨x, hx, rfl⟩
          exact ⟨by have : x ∈ Subtype.val ⁻¹' O := hOeq.symm ▸ hx; exact this, hW_sub ⟨x, hx, rfl⟩⟩
        · rintro ⟨hqO, hqD⟩
          exact ⟨⟨q, subset_closure hqD⟩, hOeq ▸ hqO, rfl⟩
      rw [hEq]; exact hOo.inter base.D_open
    have hW_conn : IsConnected W := by
      have hU_ne : {z : closedBall (0 : ℂ) 1 | z.1 ∈ U}.Nonempty := by
        obtain ⟨z, hz⟩ := hUc.nonempty; exact ⟨⟨z, ball_subset_closedBall (hUsub hz)⟩, hz⟩
      have hU_pre : IsPreconnected {z : closedBall (0 : ℂ) 1 | z.1 ∈ U} := by
        refine (IsInducing.subtypeVal.isPreconnected_image (s := {z : closedBall (0 : ℂ) 1 | z.1 ∈ U})).mp ?_
        have him : Subtype.val '' {z : closedBall (0 : ℂ) 1 | z.1 ∈ U} = U := by
          ext z; exact ⟨by rintro ⟨w, hw, rfl⟩; exact hw, fun hz => ⟨⟨z, ball_subset_closedBall (hUsub hz)⟩, hz, rfl⟩⟩
        rw [him]; exact hUc.isPreconnected
      exact (IsConnected.image ⟨hU_ne, hU_pre⟩ base.H_D base.H_D.continuous.continuousOn).image
        Subtype.val continuous_subtype_val.continuousOn
    have hcl_sub : closure {z : closedBall (0 : ℂ) 1 | z.1 ∈ U} =
        {z : closedBall (0 : ℂ) 1 | z.1 ∈ closure U} := by
      have him : Subtype.val '' {z : closedBall (0 : ℂ) 1 | z.1 ∈ U} = U := by
        ext z; exact ⟨by rintro ⟨w, hw, rfl⟩; exact hw, fun hz => ⟨⟨z, ball_subset_closedBall (hUsub hz)⟩, hz, rfl⟩⟩
      have hcl_im := (isClosed_closedBall (x := (0 : ℂ)) (ε := 1)).isClosedEmbedding_subtypeVal.closure_image_eq
        {z : closedBall (0 : ℂ) 1 | z.1 ∈ U}
      rw [him] at hcl_im
      ext z; constructor
      · intro hz; exact hcl_im ▸ ⟨z, hz, rfl⟩
      · intro hz; obtain ⟨w, hw, hEq⟩ := hcl_im.symm ▸ hz; exact Subtype.ext hEq ▸ hw
    have hembD_emb : IsClosedEmbedding embD :=
      (isClosed_closure (s := base.D)).isClosedEmbedding_subtypeVal.comp base.H_D.isClosedEmbedding
    have hW_emb : W = embD '' {z : closedBall (0 : ℂ) 1 | z.1 ∈ U} := by
      ext q; simp only [W, embD, mem_image, exists_exists_and_eq_and]
    have hcl_eq : closure W = Subtype.val '' (base.H_D '' {z : closedBall (0 : ℂ) 1 | z.1 ∈ closure U}) := by
      rw [hW_emb, hembD_emb.closure_image_eq, hcl_sub]
      ext q; simp only [embD, mem_image, exists_exists_and_eq_and]
    have hfr_eq : frontier W = Subtype.val '' (base.H_D '' {z : closedBall (0 : ℂ) 1 | z.1 ∈ frontier U}) := by
      have hfrW : frontier W = closure W \ W := by rw [frontier, hW_open.interior_eq]
      have hfrU : frontier U = closure U \ U := by rw [frontier, hUo.interior_eq]
      have hcl_emb : closure W = embD '' {z : closedBall (0 : ℂ) 1 | z.1 ∈ closure U} := by
        rw [hcl_eq]; ext q; simp only [embD, mem_image, exists_exists_and_eq_and]
      rw [hfrW, hcl_emb, hW_emb, ← Set.image_sdiff hembD_emb.injective]
      have hset : {z : closedBall (0 : ℂ) 1 | z.1 ∈ closure U} \ {z : closedBall (0 : ℂ) 1 | z.1 ∈ U} =
          {z : closedBall (0 : ℂ) 1 | z.1 ∈ frontier U} := by
        ext z; simp [hfrU]
      rw [hset]; ext q; simp only [embD, mem_image, exists_exists_and_eq_and]
    exact ⟨hW_open, hW_conn, hW_sub, hcl_eq, hfr_eq⟩
  obtain ⟨hWb_open, hWb_conn, hWb_sub, hWb_cl, hWb_fr⟩ := hpush_props hUb_open hUb_conn hUb_sub_ball
  obtain ⟨hWt_open, hWt_conn, hWt_sub, hWt_cl, hWt_fr⟩ := hpush_props hUt_open hUt_conn hUt_sub_ball
  have hembD_inj : Function.Injective embD := Subtype.val_injective.comp base.H_D.injective
  have hW_disj : Disjoint W_bot W_top := by
    rw [disjoint_left]
    rintro q ⟨_, ⟨z₁, hz₁, rfl⟩, rfl⟩ ⟨_, ⟨z₂, hz₂, rfl⟩, hEq⟩
    have hz_eq : z₁ = z₂ := hembD_inj hEq.symm
    exact disjoint_left.mp hU_disj hz₁ (hz_eq ▸ hz₂)
  have hβ_to_cut : ∀ z : closedBall (0 : ℂ) 1, z.1 ∈ β '' Icc 0 1 → (base.H_D z).1 ∈ Ray₁ ∪ Core ∪ Ray₂ := by
    rintro z ⟨v, hv, hv_eq⟩
    by_cases hv0 : v = 0
    · subst hv0; left; left
      have hz_eq : z = ⟨(base.τ₁ t₁).1, sphere_subset_closedBall (base.τ₁ t₁).2⟩ := Subtype.ext (hv_eq.symm.trans hβ0)
      rw [hz_eq, ← base.eC_val, base.τ₁_eq t₁ ht₁_cc]
      exact ⟨base.rStar₁ t₁, ⟨hrs₁.1.1.le, le_rfl⟩, rfl⟩
    · by_cases hv1 : v = 1
      · subst hv1; right
        have hz_eq : z = ⟨(base.τ₂ t₂).1, sphere_subset_closedBall (base.τ₂ t₂).2⟩ := Subtype.ext (hv_eq.symm.trans hβ1)
        rw [hz_eq, ← base.eC_val, base.τ₂_eq t₂ ht₂_cc]
        exact ⟨base.rStar₂ t₂, ⟨hrs₂.1.1.le, le_rfl⟩, rfl⟩
      · have hv_oo : v ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hv.1 (Ne.symm hv0), lt_of_le_of_ne hv.2 hv1⟩
        rcases hβ_sub ⟨v, hv_oo, hv_eq⟩ with (⟨u, hu, hEq⟩ | hcore) | ⟨u, hu, hEq⟩
        · left; left
          have hu' : u ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hu
          simp only [R₁, hu', ↓reduceDIte] at hEq
          have hz_eq : z = base.H_D.symm ⟨g.Ψ ((Real.log ((1 - u) * base.rStar₁ t₁ + u * ((4 / 5 : ℝ) * s)) : ℂ) + (t₁ : ℂ) * I),
              hR1_cl u hu'⟩ := Subtype.ext hEq.symm
          rw [hz_eq, Homeomorph.apply_symm_apply]
          exact ⟨(1 - u) * base.rStar₁ t₁ + u * ((4 / 5 : ℝ) * s),
            ⟨by nlinarith only [hrs₁.1.1, hu'.1, hu'.2], by nlinarith only [hrs₁.1.1, hu'.1, hu'.2]⟩, rfl⟩
        · left; right
          rcases hcore with ⟨w, ⟨x, hx, rfl⟩, hEq⟩
          have hz_eq : z = base.H_D.symm x := Subtype.ext hEq.symm
          rw [hz_eq, Homeomorph.apply_symm_apply]; exact hx
        · right
          have hu' : u ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hu
          simp only [R₂, hu', ↓reduceDIte] at hEq
          have hz_eq : z = base.H_D.symm ⟨ds.Ψ₂ ((Real.log ((1 - u) * ((4 / 5 : ℝ) * s) + u * base.rStar₂ t₂) : ℂ) + (t₂ : ℂ) * I),
              hR2_cl u hu'⟩ := Subtype.ext hEq.symm
          rw [hz_eq, Homeomorph.apply_symm_apply]
          exact ⟨(1 - u) * ((4 / 5 : ℝ) * s) + u * base.rStar₂ t₂,
            ⟨by nlinarith only [hrs₂.1.1, hu'.1, hu'.2], by nlinarith only [hrs₂.1.1, hu'.1, hu'.2]⟩, rfl⟩
  have hcov : base.D \ (Ray₁ ∪ Core ∪ Ray₂) ⊆ W_bot ∪ W_top := by
    rintro q ⟨hqD, hqnot⟩
    let z : closedBall (0 : ℂ) 1 := base.H_D.symm ⟨q, subset_closure hqD⟩
    have hqz : (base.H_D z).1 = q := by simp [z]
    have hz_ball : z.1 ∈ ball (0 : ℂ) 1 := (base.H_D_ball z).mpr (hqz.symm ▸ hqD)
    have hz_not_β : z.1 ∉ β '' Icc 0 1 := fun hβz => hqnot (hqz ▸ hβ_to_cut z hβz)
    have hmem : z.1 ∈ U_bot ∪ U_top := hU_union ▸ ⟨hz_ball, hz_not_β⟩
    rcases hmem with hzU | hzU
    · exact Or.inl ⟨base.H_D z, ⟨z, hzU, rfl⟩, hqz⟩
    · exact Or.inr ⟨base.H_D z, ⟨z, hzU, rfl⟩, hqz⟩
  have hfr_Wb_sub : frontier W_bot ⊆ Ray₁ ∪ Core ∪ Ray₂ ∪
      (fun z => (base.eC z).1) '' (base.τ₁ '' Icc t₁ θ₁_b ∪ C_bot ∪ base.τ₂ '' Icc t₂ θ₂_b) := by
    rw [hWb_fr]; rintro q ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    rcases (hfr_Ub ▸ hz) with hβz | ⟨w, hw, hEq⟩
    · exact Or.inl (hβ_to_cut z hβz)
    · right
      have hz_eq : z = ⟨w.1, sphere_subset_closedBall w.2⟩ := Subtype.ext hEq.symm
      exact ⟨w, hw, by dsimp only; rw [base.eC_val w, ← hz_eq]⟩
  have hfr_Wt_sub : frontier W_top ⊆ Ray₁ ∪ Core ∪ Ray₂ ∪
      (fun z => (base.eC z).1) '' (base.τ₁ '' Icc θ₁_a t₁ ∪ C_top ∪ base.τ₂ '' Icc θ₂_a t₂) := by
    rw [hWt_fr]; rintro q ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    rcases (hfr_Ut ▸ hz) with hβz | ⟨w, hw, hEq⟩
    · exact Or.inl (hβ_to_cut z hβz)
    · right
      have hz_eq : z = ⟨w.1, sphere_subset_closedBall w.2⟩ := Subtype.ext hEq.symm
      exact ⟨w, hw, by dsimp only; rw [base.eC_val w, ← hz_eq]⟩
  have hnot_Wb' : ∀ w ∈ base.τ₁ '' Ico θ₁_a t₁ ∪ C_top ∪ base.τ₂ '' Ico θ₂_a t₂,
      (base.eC w).1 ∉ closure W_bot := by
    intro w hw hcl
    rw [hWb_cl] at hcl
    rcases hcl with ⟨_, ⟨z, hz, rfl⟩, hEq⟩
    have hEq' : embD z = embD ⟨w.1, sphere_subset_closedBall w.2⟩ := by
      dsimp only [embD]; rw [hEq, base.eC_val w]
    have hz_eq := hembD_inj hEq'
    exact hnot_Ub w hw (congrArg Subtype.val hz_eq ▸ hz)
  have hnot_Wt' : ∀ w ∈ base.τ₁ '' Ioc t₁ θ₁_b ∪ C_bot ∪ base.τ₂ '' Ioc t₂ θ₂_b,
      (base.eC w).1 ∉ closure W_top := by
    intro w hw hcl
    rw [hWt_cl] at hcl
    rcases hcl with ⟨_, ⟨z, hz, rfl⟩, hEq⟩
    have hEq' : embD z = embD ⟨w.1, sphere_subset_closedBall w.2⟩ := by
      dsimp only [embD]; rw [hEq, base.eC_val w]
    have hz_eq := hembD_inj hEq'
    exact hnot_Ut w hw (congrArg Subtype.val hz_eq ▸ hz)
  exact ⟨W_bot, W_top, C_bot, C_top, hWb_open, hWb_conn, hWb_sub, hWt_open, hWt_conn, hWt_sub,
    hW_disj, hCb_conn, hCt_conn, hCb_disj, hCt_disj, hcov_sph, hCb_neg, hCt_pos, hCb1, hCb2, hCt1, hCt2,
    hcov, hfr_Wb_sub, hfr_Wt_sub, hnot_Wb', hnot_Wt'⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.thinSlab_disk_cut_at_angles
