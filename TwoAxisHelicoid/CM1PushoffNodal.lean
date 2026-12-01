import TwoAxisHelicoid.CM1PushoffNodalCycle

/-!
# Harmonic Nodal-Level Disjoint Branches Reaching the Disk Frontier

Proves:
* `cm1_harmonic_branch_hits_frontier`: no dead-end nodal branch — both exit components
  `connectedComponentIn (Z \ B_x) p_s` (`s = ±1`) meet `frontier D` (proved via
  `G(z) = f_ext(z) + i (infDist z Wᶜ - infDist z W)` and radial homotopy to `sphere p_star 2`).
* `cm1_harmonic_disjoint_nodal_branches`: given two distinct regular zero points
  `y_t, y_b ∈ interior D`, constructs disjoint compact connected nodal branches
  `σ_t, σ_b ⊆ {z ∈ D | f z = 0}` from `y_t, y_b` to `frontier D`, each avoiding the opposite
  initial half-arc at `y_t, y_b`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Function Filter Metric Topology InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace

/-! ## 6. Lemma 3: No dead-end nodal branch (`(C_x± ∩ frontier D).Nonempty`) -/

set_option maxHeartbeats 800000 in
/-- **No dead-end nodal branch.** Using `cm1_harmonic_branches_disjoint` (`p_opp ∉ C_s`), both
endpoint components `connectedComponentIn (Z \ B_x) p_s` (`s = ±1`) must meet `frontier D`. -/
theorem cm1_harmonic_branch_hits_frontier
    {f : ℂ → ℝ} (hf : HarmonicOnNhd f (ball (0 : ℂ) 1))
    {D : Set ℂ} (hDcomp : IsCompact D) (hDsub : D ⊆ ball (0 : ℂ) 1) (hDc : IsPreconnected Dᶜ)
    (H : closedBall (0 : ℂ) 1 ≃ₜ D)
    (hH : ∀ z : closedBall (0 : ℂ) 1, z.1 ∈ ball (0 : ℂ) 1 ↔ (H z).1 ∈ interior D)
    {x : ℂ} (hx : x ∈ interior D) (hfx : f x = 0) (hnc : fderiv ℝ f x ≠ 0)
    {e : OpenPartialHomeomorph ℂ (ℝ × ℝ)} {g : ℂ} (hg : g ≠ 0)
    (hxe : x ∈ e.source) (he1 : ∀ w, (e w).1 = f w)
    (heinv : HasFDerivAt e.symm (cm1ConformalInvCLM g) (e x))
    {δ : ℝ} (hδ : 0 < δ)
    (hbox_sub : Icc (-δ) δ ×ˢ Icc ((e x).2 - δ) ((e x).2 + δ) ⊆ e.target)
    (hbox_int : e.symm '' (Icc (-δ) δ ×ˢ Icc ((e x).2 - δ) ((e x).2 + δ)) ⊆ interior D)
    (s : ℝ) (hs : s = 1 ∨ s = -1) :
    let Z : Set ℂ := {z ∈ D | f z = 0}
    let B_x : Set ℂ := e.symm '' (Ioo (-δ) δ ×ˢ Ioo ((e x).2 - δ) ((e x).2 + δ))
    let p_s : ℂ := e.symm (0, (e x).2 + s * δ)
    (connectedComponentIn (Z \ B_x) p_s ∩ frontier D).Nonempty := by
  intro Z B_x p_s
  set y₀ : ℝ := (e x).2
  have hB_open : IsOpen B_x := by
    have hEq : B_x = e.source ∩ e ⁻¹' (Ioo (-δ) δ ×ˢ Ioo (y₀ - δ) (y₀ + δ)) := by
      ext w; constructor
      · rintro ⟨q, hq, rfl⟩
        have hqt : q ∈ e.target := hbox_sub ⟨⟨hq.1.1.le, hq.1.2.le⟩, ⟨hq.2.1.le, hq.2.2.le⟩⟩
        exact ⟨e.map_target hqt,
          by show e (e.symm q) ∈ Ioo (-δ) δ ×ˢ Ioo (y₀ - δ) (y₀ + δ); rw [e.right_inv hqt]; exact hq⟩
      · rintro ⟨hws, hwe⟩; exact ⟨e w, hwe, e.left_inv hws⟩
    rw [hEq]
    exact e.isOpen_inter_preimage (isOpen_Ioo.prod isOpen_Ioo)
  have hZ_closed : IsClosed Z := by
    have hcontD : Continuous (fun w : D => f w.1) :=
      continuousOn_iff_continuous_domRestrict.mp fun w hw => (hf w (hDsub hw)).1.continuousAt.continuousWithinAt
    have hEq : Z = Subtype.val '' {w : D | f w.1 = 0} := by
      ext w; constructor
      · intro hw; exact ⟨⟨w, hw.1⟩, hw.2, rfl⟩
      · rintro ⟨⟨w, hwD⟩, hfw, rfl⟩; exact ⟨hwD, hfw⟩
    rw [hEq]
    have : CompactSpace D := isCompact_iff_compactSpace.mp hDcomp
    exact ((isClosed_eq hcontD continuous_const).isCompact.image continuous_subtype_val).isClosed
  have hZB_closed : IsClosed (Z \ B_x) := hZ_closed.sdiff hB_open
  have hZB_comp : IsCompact (Z \ B_x) :=
    hDcomp.of_isClosed_subset hZB_closed (sdiff_subset.trans fun _ h => h.1)
  have hp_box : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      (0, y₀ + σ * δ) ∈ Icc (-δ) δ ×ˢ Icc (y₀ - δ) (y₀ + δ) := fun σ hσ => by
    rcases hσ with rfl | rfl <;> exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hp_ZB : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → e.symm (0, y₀ + σ * δ) ∈ Z \ B_x := by
    intro σ hσ
    refine ⟨⟨interior_subset (hbox_int ⟨_, hp_box σ hσ, rfl⟩), ?_⟩, ?_⟩
    · rw [← he1, e.right_inv (hbox_sub (hp_box σ hσ))]
    · rintro ⟨q, hq, hqeq⟩
      have hqt : q ∈ e.target := hbox_sub ⟨⟨hq.1.1.le, hq.1.2.le⟩, ⟨hq.2.1.le, hq.2.2.le⟩⟩
      have h1 : q = (0, y₀ + σ * δ) := by
        have := congrArg e hqeq; rwa [e.right_inv hqt, e.right_inv (hbox_sub (hp_box σ hσ))] at this
      rw [h1] at hq
      rcases hσ with rfl | rfl <;> linarith [hq.2.1, hq.2.2]
  have hps_ZB : p_s ∈ Z \ B_x := hp_ZB s hs
  let p_opp : ℂ := e.symm (0, y₀ + (-s) * δ)
  have hpopp_ZB : p_opp ∈ Z \ B_x := hp_ZB (-s) (by rcases hs with rfl | rfl <;> simp)
  -- `p_opp ∉ C` by `cm1_harmonic_branches_disjoint`.
  have hdisj_pn := cm1_harmonic_branches_disjoint hf hDcomp hDsub hDc H hH hx hfx hnc hg hxe he1
    heinv hδ hbox_sub hbox_int
  let C : Set ℂ := connectedComponentIn (Z \ B_x) p_s
  have hpopp_notC : p_opp ∉ C := by
    intro hmem
    rcases hs with rfl | rfl
    · have hp1 : p_s = e.symm (0, y₀ + δ) := by dsimp [p_s]; congr 2; ring
      have hp2 : p_opp = e.symm (0, y₀ - δ) := by dsimp [p_opp]; congr 2; ring
      dsimp only [C] at hmem; rw [hp1] at hmem
      have hself : p_opp ∈ connectedComponentIn (Z \ B_x) (e.symm (0, y₀ - δ)) := by
        rw [← hp2]; exact mem_connectedComponentIn hpopp_ZB
      exact Set.disjoint_left.mp hdisj_pn hmem hself
    · have hp1 : p_s = e.symm (0, y₀ - δ) := by dsimp [p_s]; congr 2; ring
      have hp2 : p_opp = e.symm (0, y₀ + δ) := by dsimp [p_opp]; congr 2; ring
      dsimp only [C] at hmem; rw [hp1] at hmem
      have hself : p_opp ∈ connectedComponentIn (Z \ B_x) (e.symm (0, y₀ + δ)) := by
        rw [← hp2]; exact mem_connectedComponentIn hpopp_ZB
      exact Set.disjoint_left.mp hdisj_pn hself hmem
  -- Suppose for contradiction that `C ∩ frontier D = ∅`.
  by_contra hEmpty
  rw [Set.not_nonempty_iff_eq_empty] at hEmpty
  -- Separate `C` by a clopen `A ⊆ Z \ B_x` disjoint from `frontier D ∪ {p_opp}`.
  have hclopen_exists : ∃ A : Set ℂ, IsClosed A ∧ IsClosed ((Z \ B_x) \ A) ∧
      C ⊆ A ∧ A ⊆ Z \ B_x ∧ Disjoint A (frontier D ∪ {p_opp}) := by
    let Y_sp := (Z \ B_x : Set ℂ)
    have : CompactSpace Y_sp := isCompact_iff_compactSpace.mp hZB_comp
    let p0 : Y_sp := ⟨p_s, hps_ZB⟩
    let F_bad : Set Y_sp := (Subtype.val : Y_sp → ℂ) ⁻¹' (frontier D ∪ {p_opp})
    have hF_closed : IsClosed F_bad :=
      (isClosed_frontier.union isClosed_singleton).preimage continuous_subtype_val
    have hC_sub_eq : connectedComponent p0 = (Subtype.val : Y_sp → ℂ) ⁻¹' C := by
      ext ⟨w, hw⟩
      constructor
      · intro hmem
        have himg : IsPreconnected ((Subtype.val : Y_sp → ℂ) '' connectedComponent p0) :=
          isPreconnected_connectedComponent.image Subtype.val continuous_subtype_val.continuousOn
        have hsub : (Subtype.val : Y_sp → ℂ) '' connectedComponent p0 ⊆ Z \ B_x := by
          rintro _ ⟨⟨y, hy⟩, -, rfl⟩; exact hy
        exact himg.subset_connectedComponentIn ⟨p0, mem_connectedComponent, rfl⟩ hsub
          ⟨⟨w, hw⟩, hmem, rfl⟩
      · intro hmem
        have hpre_conn : IsPreconnected ((Subtype.val : Y_sp → ℂ) ⁻¹' C) := by
          intro U V hU hV hsub hneU hneV
          obtain ⟨O₁, hO₁, rfl⟩ := isOpen_induced_iff.mp hU
          obtain ⟨O₂, hO₂, rfl⟩ := isOpen_induced_iff.mp hV
          have hC_sub : C ⊆ O₁ ∪ O₂ := fun y hy => by
            have hyZB := connectedComponentIn_subset _ _ hy
            exact hsub (show (⟨y, hyZB⟩ : Y_sp) ∈ (Subtype.val : Y_sp → ℂ) ⁻¹' C from hy)
          obtain ⟨⟨y₁, hy₁⟩, hy₁C, hy₁O₁⟩ := hneU
          obtain ⟨⟨y₂, hy₂⟩, hy₂C, hy₂O₂⟩ := hneV
          obtain ⟨y, hyC, hyO₁, hyO₂⟩ :=
            isPreconnected_connectedComponentIn O₁ O₂ hO₁ hO₂ hC_sub ⟨y₁, hy₁C, hy₁O₁⟩ ⟨y₂, hy₂C, hy₂O₂⟩
          exact ⟨⟨y, connectedComponentIn_subset _ _ hyC⟩, hyC, hyO₁, hyO₂⟩
        exact hpre_conn.subset_connectedComponent (mem_connectedComponentIn hps_ZB) hmem
    have hF_disj : Disjoint (connectedComponent p0) F_bad := by
      rw [Set.disjoint_left]
      intro ⟨w, hw⟩ hwC hwF
      have hwC' : w ∈ C := by simpa only [hC_sub_eq, mem_preimage] using hwC
      rcases hwF with hwFr | hwOpp
      · have : w ∈ C ∩ frontier D := ⟨hwC', hwFr⟩
        rw [hEmpty] at this; exact this
      · rw [mem_singleton_iff] at hwOpp; exact hpopp_notC (hwOpp ▸ hwC')
    have hcov : F_bad ⊆ ⋃ U : {U : Set Y_sp // IsClopen U ∧ p0 ∈ U}, U.1ᶜ := by
      intro w hwF
      have hnot_cc : w ∉ connectedComponent p0 := fun h => Set.disjoint_left.mp hF_disj h hwF
      rw [connectedComponent_eq_iInter_isClopen, mem_iInter] at hnot_cc
      push Not at hnot_cc
      obtain ⟨U, hU⟩ := hnot_cc
      exact mem_iUnion.mpr ⟨U, hU⟩
    obtain ⟨t, ht⟩ := hF_closed.isCompact.elim_finite_subcover
      (fun U : {U : Set Y_sp // IsClopen U ∧ p0 ∈ U} => U.1ᶜ)
      (fun U => U.2.1.isClosed.isOpen_compl) hcov
    let A_sub : Set Y_sp := ⋂ U ∈ t, U.1
    have hA_clopen : IsClopen A_sub := isClopen_biInter_finset fun U _ => U.2.1
    have hp0_A : p0 ∈ A_sub := mem_iInter₂.mpr fun U _ => U.2.2
    have hC_sub_A : connectedComponent p0 ⊆ A_sub :=
      isPreconnected_connectedComponent.subset_left_of_subset_union hA_clopen.isOpen
        hA_clopen.compl.isOpen disjoint_compl_right
        (fun z _ => Classical.em (z ∈ A_sub)) ⟨p0, mem_connectedComponent, hp0_A⟩
    have hA_disj_F : Disjoint A_sub F_bad := by
      rw [Set.disjoint_left]
      intro w hwA hwF
      obtain ⟨U, hUt, hwU⟩ := mem_iUnion₂.mp (ht hwF)
      exact hwU (mem_iInter₂.mp hwA U hUt)
    let A : Set ℂ := Subtype.val '' A_sub
    have hA_sub : A ⊆ Z \ B_x := by rintro _ ⟨⟨w, hw⟩, -, rfl⟩; exact hw
    have hA_closed : IsClosed A :=
      (hA_clopen.isClosed.isCompact.image continuous_subtype_val).isClosed
    have hRest_eq : (Z \ B_x) \ A = Subtype.val '' (A_subᶜ) := by
      ext w; constructor
      · rintro ⟨hw, hwA⟩; exact ⟨⟨w, hw⟩, fun h => hwA ⟨⟨w, hw⟩, h, rfl⟩, rfl⟩
      · rintro ⟨⟨w, hw⟩, hwA, rfl⟩
        exact ⟨hw, fun ⟨⟨w', hw'⟩, h1, h2⟩ => hwA (by subst h2; exact h1)⟩
    have hRest_closed : IsClosed ((Z \ B_x) \ A) := by
      rw [hRest_eq]
      exact (hA_clopen.compl.isClosed.isCompact.image continuous_subtype_val).isClosed
    refine ⟨A, hA_closed, hRest_closed, ?_, hA_sub, ?_⟩
    · intro w hwC
      have hwZB : w ∈ Z \ B_x := connectedComponentIn_subset _ _ hwC
      have hwCC : (⟨w, hwZB⟩ : Y_sp) ∈ connectedComponent p0 := by
        simpa only [hC_sub_eq, mem_preimage] using hwC
      exact ⟨⟨w, hwZB⟩, hC_sub_A hwCC, rfl⟩
    · rw [Set.disjoint_left]
      rintro _ ⟨⟨w, hw⟩, hwA, rfl⟩ hwF
      exact Set.disjoint_left.mp hA_disj_F hwA hwF
  obtain ⟨A, hA_closed, hRest_closed, hCA, hA_sub, hA_disj_bad⟩ := hclopen_exists
  have hA_comp : IsCompact A := hZB_comp.of_isClosed_subset hA_closed hA_sub
  have hp_in_A : p_s ∈ A := hCA (mem_connectedComponentIn hps_ZB)
  -- `K_bad := ((Z \ B_x) \ A) ∪ frontier D ∪ e.symm '' ([-δ, δ] × I_bad)` is closed and disjoint from `A`.
  let I_bad : Set ℝ := if s = 1 then Icc (y₀ - δ) (y₀ + δ / 2) else Icc (y₀ - δ / 2) (y₀ + δ)
  let B_bad : Set ℂ := e.symm '' (Icc (-δ) δ ×ˢ I_bad)
  have hIbad_sub : Icc (-δ) δ ×ˢ I_bad ⊆ Icc (-δ) δ ×ˢ Icc (y₀ - δ) (y₀ + δ) := fun q hq => by
    refine ⟨hq.1, ?_⟩
    dsimp only [I_bad] at hq
    rcases hs with rfl | rfl
    · simp only [↓reduceIte] at hq; exact ⟨hq.2.1, by linarith [hq.2.2]⟩
    · simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte] at hq
      exact ⟨by linarith [hq.2.1], hq.2.2⟩
  have hBbad_comp : IsCompact B_bad :=
    (isCompact_Icc.prod (by dsimp only [I_bad]; split_ifs <;> exact isCompact_Icc)).image_of_continuousOn
      (e.continuousOn_symm.mono (hIbad_sub.trans hbox_sub))
  let K_bad : Set ℂ := ((Z \ B_x) \ A) ∪ frontier D ∪ B_bad
  have hKbad_closed : IsClosed K_bad :=
    (hRest_closed.union isClosed_frontier).union hBbad_comp.isClosed
  have hA_disj_Kbad : Disjoint A K_bad := by
    rw [Set.disjoint_left]
    intro w hwA hwK
    rcases hwK with (hwR | hwFr) | ⟨q, hq, rfl⟩
    · exact hwR.2 hwA
    · exact Set.disjoint_left.mp hA_disj_bad hwA (Or.inl hwFr)
    · have hwZB := hA_sub hwA
      have hqt : q ∈ e.target := hbox_sub (hIbad_sub hq)
      have hq1 : q.1 = 0 := by
        have h0 := hwZB.1.2; rw [← he1, e.right_inv hqt] at h0; exact h0
      have hnotB : q ∉ Ioo (-δ) δ ×ˢ Ioo (y₀ - δ) (y₀ + δ) := fun hq_in =>
        hwZB.2 ⟨q, hq_in, rfl⟩
      have hq2_eq : q.2 = y₀ + (-s) * δ := by
        dsimp only [I_bad] at hq
        rcases hs with rfl | rfl
        · simp only [↓reduceIte] at hq
          by_contra hne
          exact hnotB ⟨⟨by linarith, by linarith⟩,
            ⟨lt_of_le_of_ne hq.2.1 (by intro h; exact hne (by linarith)), by linarith [hq.2.2]⟩⟩
        · simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte] at hq
          by_contra hne
          exact hnotB ⟨⟨by linarith, by linarith⟩,
            ⟨by linarith [hq.2.1], lt_of_le_of_ne hq.2.2 (by intro h; exact hne (by linarith))⟩⟩
      have hw_eq : e.symm q = p_opp := by
        dsimp only [p_opp]; congr 1; exact Prod.ext hq1 hq2_eq
      exact Set.disjoint_left.mp hA_disj_bad hwA (Or.inr (by rw [hw_eq]; exact mem_singleton _))
  -- Open thickening `O₁` of `A` with `closure O₁ ⊆ interior D` and `Disjoint (closure O₁) K_bad`.
  have hA_sub_open : A ⊆ (K_bad ∪ Dᶜ)ᶜ := fun w hwA h => by
    rcases h with hK | hDc'
    · exact Set.disjoint_left.mp hA_disj_Kbad hwA hK
    · exact hDc' (hA_sub hwA).1.1
  have hKbad_Dc_closed : IsClosed (K_bad ∪ Dᶜ) := by
    have hEq : K_bad ∪ Dᶜ = K_bad ∪ (interior D)ᶜ := by
      ext w; constructor
      · rintro (hK | hDc')
        · exact Or.inl hK
        · exact Or.inr fun hint => hDc' (interior_subset hint)
      · rintro (hK | hnotInt)
        · exact Or.inl hK
        · by_cases hwD : w ∈ D
          · exact Or.inl (Or.inl (Or.inr ⟨subset_closure hwD, hnotInt⟩))
          · exact Or.inr hwD
    rw [hEq]
    exact hKbad_closed.union isOpen_interior.isClosed_compl
  have hsep_exists : ∃ r_sep > 0, ∀ w ∈ A, closedBall w r_sep ⊆ (K_bad ∪ Dᶜ)ᶜ := by
    have hcont : Continuous (fun w => infDist w (K_bad ∪ Dᶜ)) := continuous_infDist_pt _
    have hne : (K_bad ∪ Dᶜ).Nonempty := ⟨2, Or.inr fun h2D => by
      have : ‖(2 : ℂ)‖ < 1 := by simpa [mem_ball, dist_zero_right] using hDsub h2D
      norm_num at this⟩
    obtain ⟨w₀, hw₀A, hmin⟩ := hA_comp.exists_isMinOn ⟨p_s, hp_in_A⟩ hcont.continuousOn
    have hpos : 0 < infDist w₀ (K_bad ∪ Dᶜ) :=
      (hKbad_Dc_closed.notMem_iff_infDist_pos hne).mp (hA_sub_open hw₀A)
    refine ⟨infDist w₀ (K_bad ∪ Dᶜ) / 2, half_pos hpos, fun w hwA z hz hbad => ?_⟩
    have hle1 : infDist w₀ (K_bad ∪ Dᶜ) ≤ infDist w (K_bad ∪ Dᶜ) := isMinOn_iff.mp hmin w hwA
    have hle2 : infDist w (K_bad ∪ Dᶜ) ≤ dist w z := infDist_le_dist_of_mem hbad
    rw [mem_closedBall, dist_comm] at hz
    linarith
  obtain ⟨r_sep, hr_sep_pos, hr_sep⟩ := hsep_exists
  let O₁ : Set ℂ := thickening (r_sep / 2) A
  have hO₁_open : IsOpen O₁ := isOpen_thickening
  have hclO₁_sub : closure O₁ ⊆ (K_bad ∪ Dᶜ)ᶜ := by
    intro z hz
    have hinf_le : infDist z A ≤ r_sep / 2 := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨u, huB, huO⟩ := mem_closure_iff.mp hz (ball z ε) isOpen_ball (mem_ball_self hε)
      obtain ⟨a, haA, hua⟩ := mem_thickening_iff.mp huO
      have h1 : infDist z A ≤ dist z a := infDist_le_dist_of_mem haA
      have h2 : dist z a ≤ dist z u + dist u a := dist_triangle z u a
      have h3 : dist z u < ε := by rw [dist_comm]; exact mem_ball.mp huB
      linarith
    obtain ⟨w, hwA, hdw⟩ := hA_comp.exists_infDist_eq_dist ⟨p_s, hp_in_A⟩ z
    have hle : dist z w ≤ r_sep / 2 := by rw [← hdw]; exact hinf_le
    exact hr_sep w hwA (mem_closedBall.mpr (by linarith))
  have hclO₁_int : closure O₁ ⊆ interior D := fun z hz => by
    have h1 := hclO₁_sub hz
    have hzD : z ∈ D := by by_contra h; exact h1 (Or.inr h)
    by_contra hnotInt
    exact h1 (Or.inl (Or.inl (Or.inr ⟨subset_closure hzD, hnotInt⟩)))
  -- Choose `ε, η ∈ (0, δ/8)` so `e.symm '' ([-ε, ε] × [y₀ + s*δ - η, y₀ + s*δ + η]) ⊆ O₁ ∩ interior D`
  -- and `[-ε, ε] × [y₀ + s*δ - η, y₀ + s*δ + η] ⊆ e.target`.
  have htarget_nhd : e.target ∩ e.symm ⁻¹' O₁ ∈ 𝓝 (0, y₀ + s * δ) := by
    have hpt : (0, y₀ + s * δ) ∈ e.target := hbox_sub (hp_box s hs)
    exact Filter.inter_mem (e.open_target.mem_nhds hpt)
      ((e.symm.continuousAt hpt).preimage_mem_nhds
        (hO₁_open.mem_nhds (self_subset_thickening (half_pos hr_sep_pos) A hp_in_A)))
  obtain ⟨r_cap, hr_cap_pos, hr_cap⟩ := Metric.mem_nhds_iff.mp htarget_nhd
  let ε : ℝ := min (r_cap / 2) (δ / 8)
  have hε_pos : 0 < ε := lt_min (half_pos hr_cap_pos) (by positivity)
  have hcap_in : ∀ q : ℝ × ℝ, q.1 ∈ Icc (-ε) ε → |q.2 - (y₀ + s * δ)| ≤ ε →
      q ∈ e.target ∧ e.symm q ∈ O₁ := by
    intro q hq1 hq2
    apply hr_cap
    rw [mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
    have h1 : |q.1| ≤ ε := abs_le.mpr hq1
    exact max_lt (h1.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr_cap_pos)))
      (hq2.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr_cap_pos)))
  -- Build `R_open` and `O := (O₁ \ closure B_x) ∪ R_open`.
  let v_star : ℝ := y₀ + s * (3 * δ / 4)
  let p_star : ℂ := e.symm (0, v_star)
  let I_cap_open : Set ℝ :=
    if s = 1 then Ioo (y₀ + 3 * δ / 4) (y₀ + δ + ε) else Ioo (y₀ - δ - ε) (y₀ - 3 * δ / 4)
  let I_cap_closed : Set ℝ :=
    if s = 1 then Icc (y₀ + 3 * δ / 4) (y₀ + δ + ε) else Icc (y₀ - δ - ε) (y₀ - 3 * δ / 4)
  have hIcap_tgt : Icc (-ε) ε ×ˢ I_cap_closed ⊆ e.target := by
    intro q ⟨hq1, hq2⟩
    by_cases h1 : |q.2 - (y₀ + s * δ)| ≤ ε
    · exact (hcap_in q hq1 h1).1
    · push Not at h1
      refine hbox_sub ⟨⟨by linarith [hq1.1, min_le_right (r_cap / 2) (δ / 8)],
        by linarith [hq1.2, min_le_right (r_cap / 2) (δ / 8)]⟩, ?_⟩
      dsimp only [I_cap_closed] at hq2
      rcases hs with rfl | rfl
      · simp only [↓reduceIte] at hq2
        have hlt : q.2 < y₀ + δ := by
          by_contra hge; push Not at hge
          have : |q.2 - (y₀ + 1 * δ)| ≤ ε := by rw [abs_of_nonneg (by linarith)]; linarith [hq2.2]
          linarith
        exact ⟨by linarith [hq2.1], hlt.le⟩
      · simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte] at hq2
        have hgt : y₀ - δ < q.2 := by
          by_contra hle; push Not at hle
          have : |q.2 - (y₀ + (-1) * δ)| ≤ ε := by rw [abs_of_nonpos (by linarith)]; linarith [hq2.1]
          linarith
        exact ⟨hgt.le, by linarith [hq2.2]⟩
  let R_open : Set ℂ := e.symm '' (Ioo (-ε) ε ×ˢ I_cap_open)
  have hRopen_open : IsOpen R_open := by
    have hEq : R_open = e.source ∩ e ⁻¹' (Ioo (-ε) ε ×ˢ I_cap_open) := by
      ext w; constructor
      · rintro ⟨q, hq, rfl⟩
        have hqt : q ∈ e.target := hIcap_tgt ⟨⟨hq.1.1.le, hq.1.2.le⟩, by
          dsimp only [I_cap_open, I_cap_closed] at hq ⊢; split_ifs at hq ⊢ <;> exact ⟨hq.2.1.le, hq.2.2.le⟩⟩
        exact ⟨e.map_target hqt,
          by show e (e.symm q) ∈ Ioo (-ε) ε ×ˢ I_cap_open; rw [e.right_inv hqt]; exact hq⟩
      · rintro ⟨hws, hwe⟩; exact ⟨e w, hwe, e.left_inv hws⟩
    rw [hEq]
    exact e.isOpen_inter_preimage (isOpen_Ioo.prod (by dsimp only [I_cap_open]; split_ifs <;> exact isOpen_Ioo))
  have hclR_sub : closure R_open ⊆ e.symm '' (Icc (-ε) ε ×ˢ I_cap_closed) := by
    have hcomp : IsCompact (e.symm '' (Icc (-ε) ε ×ˢ I_cap_closed)) :=
      (isCompact_Icc.prod (by dsimp only [I_cap_closed]; split_ifs <;> exact isCompact_Icc)).image_of_continuousOn
        (e.continuousOn_symm.mono hIcap_tgt)
    refine closure_minimal ?_ hcomp.isClosed
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨q, ⟨⟨hq.1.1.le, hq.1.2.le⟩, by
      dsimp only [I_cap_open, I_cap_closed] at hq ⊢; split_ifs at hq ⊢ <;> exact ⟨hq.2.1.le, hq.2.2.le⟩⟩, rfl⟩
  have hclB_eq : closure B_x = e.symm '' (Icc (-δ) δ ×ˢ Icc (y₀ - δ) (y₀ + δ)) := by
    have hcomp : IsCompact (e.symm '' (Icc (-δ) δ ×ˢ Icc (y₀ - δ) (y₀ + δ))) :=
      (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn (e.continuousOn_symm.mono hbox_sub)
    apply Subset.antisymm
    · refine closure_minimal ?_ hcomp.isClosed
      rintro _ ⟨q, hq, rfl⟩; exact ⟨q, ⟨⟨hq.1.1.le, hq.1.2.le⟩, ⟨hq.2.1.le, hq.2.2.le⟩⟩, rfl⟩
    · rintro _ ⟨q, hq, rfl⟩
      have hq_cl : q ∈ closure (Ioo (-δ) δ ×ˢ Ioo (y₀ - δ) (y₀ + δ)) := by
        rw [closure_prod_eq, closure_Ioo (by linarith), closure_Ioo (by linarith)]; exact hq
      rw [_root_.mem_closure_iff]
      intro U hU heq_in
      have hpre := (e.symm.continuousAt (hbox_sub hq)).preimage_mem_nhds (hU.mem_nhds heq_in)
      obtain ⟨r, hr, hsubr⟩ := Metric.mem_nhds_iff.mp hpre
      obtain ⟨q', hq'B, hq'I⟩ := _root_.mem_closure_iff.mp hq_cl (ball q r) isOpen_ball (mem_ball_self hr)
      exact ⟨e.symm q', hsubr hq'B, ⟨q', hq'I, rfl⟩⟩
  let O : Set ℂ := (O₁ \ closure B_x) ∪ R_open
  have hO_open : IsOpen O := (hO₁_open.sdiff isClosed_closure).union hRopen_open
  have hps_in_R : p_s ∈ R_open := by
    refine ⟨(0, y₀ + s * δ), ⟨⟨by linarith, by linarith⟩, ?_⟩, rfl⟩
    dsimp only [I_cap_open]
    rcases hs with rfl | rfl
    · simp only [↓reduceIte]; exact ⟨by linarith, by linarith⟩
    · simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte]; exact ⟨by linarith, by linarith⟩
  have hps_in_O : p_s ∈ O := Or.inr hps_in_R
  have hclO_int : closure O ⊆ interior D := by
    rw [closure_union]
    refine union_subset ((closure_mono sdiff_subset).trans hclO₁_int) ?_
    refine hclR_sub.trans ?_
    rintro _ ⟨q, hq, rfl⟩
    by_cases h1 : |q.2 - (y₀ + s * δ)| ≤ ε
    · exact hclO₁_int (subset_closure (hcap_in q hq.1 h1).2)
    · push Not at h1
      refine hbox_int ⟨q, ⟨⟨by linarith [hq.1.1, min_le_right (r_cap / 2) (δ / 8)],
        by linarith [hq.1.2, min_le_right (r_cap / 2) (δ / 8)]⟩, ?_⟩, rfl⟩
      dsimp only [I_cap_closed] at hq
      rcases hs with rfl | rfl
      · simp only [↓reduceIte] at hq
        have hlt : q.2 < y₀ + δ := by
          by_contra hge; push Not at hge
          have : |q.2 - (y₀ + 1 * δ)| ≤ ε := by rw [abs_of_nonneg (by linarith)]; linarith [hq.2.2]
          linarith
        exact ⟨by linarith [hq.2.1], hlt.le⟩
      · simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte] at hq
        have hgt : y₀ - δ < q.2 := by
          by_contra hle; push Not at hle
          have : |q.2 - (y₀ + (-1) * δ)| ≤ ε := by rw [abs_of_nonpos (by linarith)]; linarith [hq.2.1]
          linarith
        exact ⟨hgt.le, by linarith [hq.2.2]⟩
  -- Key property: `frontier O ∩ Z ⊆ {p_star}`.
  have hfrO_Z : ∀ w ∈ frontier O, w ∈ Z → w = p_star := by
    intro w hwfr hwZ
    by_cases hwB : w ∈ B_x
    · obtain ⟨q, hq, rfl⟩ := hwB
      have hqt : q ∈ e.target := hbox_sub ⟨⟨hq.1.1.le, hq.1.2.le⟩, ⟨hq.2.1.le, hq.2.2.le⟩⟩
      have hq1 : q.1 = 0 := by have := hwZ.2; rw [← he1, e.right_inv hqt] at this; exact this
      have hnot_cl : e.symm q ∉ closure (O₁ \ closure B_x) := fun hmem => by
        obtain ⟨y, hyB, hyO⟩ := _root_.mem_closure_iff.mp hmem B_x hB_open ⟨q, hq, rfl⟩
        exact hyO.2 (subset_closure hyB)
      have hin_clR : e.symm q ∈ closure R_open := by
        have h1 := hwfr.1; rw [closure_union] at h1; exact h1.resolve_left hnot_cl
      obtain ⟨q', hq', hq'eq⟩ := hclR_sub hin_clR
      have hqq' : q = q' := by
        have := congrArg e hq'eq; rw [e.right_inv hqt, e.right_inv (hIcap_tgt hq')] at this; exact this.symm
      subst hqq'
      have hnotR : e.symm q ∉ R_open := fun h => hwfr.2 (hO_open.interior_eq.symm ▸ Or.inr h)
      have hq2_eq : q.2 = v_star := by
        dsimp only [I_cap_closed, v_star] at hq' ⊢
        rcases hs with rfl | rfl
        · simp only [↓reduceIte, one_mul] at hq' ⊢
          refine le_antisymm ?_ hq'.2.1
          by_contra hgt; push Not at hgt
          exact hnotR ⟨q, ⟨⟨by linarith, by linarith⟩,
            by simp only [I_cap_open, ↓reduceIte]; exact ⟨hgt, by linarith [hq.2.2]⟩⟩, rfl⟩
        · simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte, neg_one_mul, ← sub_eq_add_neg] at hq' ⊢
          refine le_antisymm hq'.2.2 ?_
          by_contra hlt; push Not at hlt
          exact hnotR ⟨q, ⟨⟨by linarith, by linarith⟩,
            by simp only [I_cap_open, show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte]
               exact ⟨by linarith [hq.2.1], hlt⟩⟩, rfl⟩
      dsimp only [p_star]; congr 1; exact Prod.ext hq1 hq2_eq
    · exfalso
      have hwZB : w ∈ Z \ B_x := ⟨hwZ, hwB⟩
      by_cases hwA : w ∈ A
      · have hwO₁ : w ∈ O₁ := self_subset_thickening (half_pos hr_sep_pos) A hwA
        by_cases hwclB : w ∈ closure B_x
        · rw [hclB_eq] at hwclB
          obtain ⟨q, hq, rfl⟩ := hwclB
          have hqt : q ∈ e.target := hbox_sub hq
          have hq1 : q.1 = 0 := by have := hwZ.2; rw [← he1, e.right_inv hqt] at this; exact this
          have hnotB' : q ∉ Ioo (-δ) δ ×ˢ Ioo (y₀ - δ) (y₀ + δ) := fun h => hwB ⟨q, h, rfl⟩
          have hq2_or : q.2 = y₀ + δ ∨ q.2 = y₀ - δ := by
            by_contra hneither; push Not at hneither
            exact hnotB' ⟨⟨by linarith, by linarith⟩,
              ⟨lt_of_le_of_ne hq.2.1 hneither.2.symm, lt_of_le_of_ne hq.2.2 hneither.1⟩⟩
          have hq_eq_ps : e.symm q = p_s := by
            rcases hq2_or with hq2 | hq2 <;> rcases hs with rfl | rfl
            · dsimp [p_s]; congr 1; exact Prod.ext hq1 (by linarith)
            · exfalso
              have heq : e.symm q = p_opp := by dsimp [p_opp]; congr 1; exact Prod.ext hq1 (by linarith)
              exact Set.disjoint_left.mp hA_disj_bad hwA (Or.inr (by rw [heq]; exact mem_singleton _))
            · exfalso
              have heq : e.symm q = p_opp := by dsimp [p_opp]; congr 1; exact Prod.ext hq1 (by linarith)
              exact Set.disjoint_left.mp hA_disj_bad hwA (Or.inr (by rw [heq]; exact mem_singleton _))
            · dsimp [p_s]; congr 1; exact Prod.ext hq1 (by linarith)
          exact hwfr.2 (hO_open.interior_eq.symm ▸ (hq_eq_ps ▸ hps_in_O))
        · exact hwfr.2 (hO_open.interior_eq.symm ▸ Or.inl ⟨hwO₁, hwclB⟩)
      · have hwKbad : w ∈ K_bad := Or.inl (Or.inl ⟨hwZB, hwA⟩)
        have hw_not_clO₁ : w ∉ closure O₁ := fun h => hclO₁_sub h (Or.inl hwKbad)
        have hw_clR : w ∈ closure R_open := by
          have h1 := hwfr.1; rw [closure_union] at h1
          exact h1.resolve_left (fun h => hw_not_clO₁ (closure_mono sdiff_subset h))
        obtain ⟨q, hq, rfl⟩ := hclR_sub hw_clR
        have hq2_near : |q.2 - (y₀ + s * δ)| ≤ ε := by
          by_contra hfar; push Not at hfar
          -- Then `q ∈ Ioo (-δ) δ ×ˢ Ioo (y₀ - δ) (y₀ + δ)`, contradicting `hwB`.
          dsimp only [I_cap_closed] at hq
          rcases hs with rfl | rfl
          · simp only [↓reduceIte] at hq
            have hlt : q.2 < y₀ + δ := by
              by_contra hge; push Not at hge
              have : |q.2 - (y₀ + 1 * δ)| ≤ ε := by rw [abs_of_nonneg (by linarith)]; linarith [hq.2.2]
              linarith
            exact hwB ⟨q, ⟨⟨by linarith [hq.1.1, min_le_right (r_cap / 2) (δ / 8)],
              by linarith [hq.1.2, min_le_right (r_cap / 2) (δ / 8)]⟩,
              ⟨by linarith [hq.2.1], hlt⟩⟩, rfl⟩
          · simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte] at hq
            have hgt : y₀ - δ < q.2 := by
              by_contra hle; push Not at hle
              have : |q.2 - (y₀ + (-1) * δ)| ≤ ε := by rw [abs_of_nonpos (by linarith)]; linarith [hq.2.1]
              linarith
            exact hwB ⟨q, ⟨⟨by linarith [hq.1.1, min_le_right (r_cap / 2) (δ / 8)],
              by linarith [hq.1.2, min_le_right (r_cap / 2) (δ / 8)]⟩,
              ⟨hgt, by linarith [hq.2.2]⟩⟩, rfl⟩
        exact hw_not_clO₁ (subset_closure (hcap_in q hq.1 hq2_near).2)
  -- Fill `O₀ := connectedComponentIn O p_s` from `2 : ℂ`.
  let O₀ : Set ℂ := connectedComponentIn O p_s
  have hO₀_open : IsOpen O₀ := hO_open.connectedComponentIn
  let W : Set ℂ := fillAwayFrom (2 : ℂ) O₀
  have hW_open : IsOpen W := isOpen_fillAwayFrom hO₀_open
  have h2_Dc : (2 : ℂ) ∈ Dᶜ := fun h2D => by
    have : ‖(2 : ℂ)‖ < 1 := by simpa [mem_ball, dist_zero_right] using hDsub h2D
    norm_num at this
  have hO₀_sub_int : O₀ ⊆ interior D := (connectedComponentIn_subset O p_s).trans (subset_closure.trans hclO_int)
  have hDc_sub_Wc : Dᶜ ⊆ Wᶜ := by
    have hWc_eq : Wᶜ = connectedComponentIn O₀ᶜ (2 : ℂ) := by simp [W, fillAwayFrom]
    rw [hWc_eq]
    exact hDc.subset_connectedComponentIn h2_Dc (fun w hw hO => hw (interior_subset (hO₀_sub_int hO)))
  have hW_sub_D : W ⊆ D := fun w hw => by by_contra h; exact hDc_sub_Wc h hw
  have hfrW_sub_frO : frontier W ⊆ frontier O :=
    (frontier_fillAwayFrom_subset hO₀_open 2).trans (frontier_open_component_subset hO_open p_s)
  have hclW_int : closure W ⊆ interior D := by
    intro w hw
    by_cases hwfr : w ∈ frontier W
    · exact hclO_int (frontier_subset_closure (hfrW_sub_frO hwfr))
    · have hwW : w ∈ W := by
        by_contra hnotW; exact hwfr ⟨hw, by rw [hW_open.interior_eq]; exact hnotW⟩
      have hwD : w ∈ D := hW_sub_D hwW
      exact mem_interior.mpr ⟨W, hW_sub_D, hW_open, hwW⟩
  have hW_comp : IsCompact (closure W) :=
    hDcomp.of_isClosed_subset isClosed_closure (hclW_int.trans interior_subset)
  have hW_conn : IsConnected W :=
    fillAwayFrom_isConnected (fun h => h2_Dc (interior_subset (hO₀_sub_int h))) hO₀_open
      (isConnected_connectedComponentIn_iff.mpr hps_in_O) (fun _ _ => hW_open.connectedComponentIn)
  have hfrW_conn : IsPreconnected (frontier W) :=
    simply_connected_open_frontier hW_open hW_conn.isPreconnected
      (by simpa [W, fillAwayFrom] using (isPreconnected_connectedComponentIn : IsPreconnected (connectedComponentIn O₀ᶜ 2)))
  have hfrW_Z : ∀ w ∈ frontier W, f w = 0 → w = p_star := fun w hw hfw =>
    hfrO_Z w (hfrW_sub_frO hw) ⟨interior_subset (hclW_int (frontier_subset_closure hw)), hfw⟩
  -- `p_star` MUST lie in `frontier W` (otherwise `f ≠ 0` on connected `frontier W`, contradicting `f p_s = 0`).
  have hpstar_frW : p_star ∈ frontier W := by
    by_contra hnot
    have hf_ne : ∀ w ∈ frontier W, f w ≠ 0 := fun w hw h0 => hnot (hfrW_Z w hw h0 ▸ hw)
    have hcont_fr : ContinuousOn f (frontier W) := fun w hw =>
      (hf w (hDsub (interior_subset (hclW_int (frontier_subset_closure hw))))).1.continuousAt.continuousWithinAt
    have himg : IsPreconnected (f '' frontier W) := hfrW_conn.image f hcont_fr
    have hsign : (∀ w ∈ frontier W, 0 < f w) ∨ (∀ w ∈ frontier W, f w < 0) := by
      rcases (frontier W).eq_empty_or_nonempty with hem | ⟨w₁, hw₁⟩
      · left; intro w hw; rw [hem] at hw; exact hw.elim
      · rcases lt_or_gt_of_ne (hf_ne w₁ hw₁) with hneg | hpos
        · right; intro w hw
          by_contra hge; push Not at hge
          have hpos_w : 0 < f w := lt_of_le_of_ne hge (hf_ne w hw).symm
          have h0_mem : (0 : ℝ) ∈ f '' frontier W :=
            himg.ordConnected.out ⟨w₁, hw₁, rfl⟩ ⟨w, hw, rfl⟩ ⟨hneg.le, hpos_w.le⟩
          obtain ⟨w₀, hw₀, hfw₀⟩ := h0_mem
          exact hf_ne w₀ hw₀ hfw₀
        · left; intro w hw
          by_contra hle; push Not at hle
          have hneg_w : f w < 0 := lt_of_le_of_ne hle (hf_ne w hw)
          have h0_mem : (0 : ℝ) ∈ f '' frontier W :=
            himg.ordConnected.out ⟨w, hw, rfl⟩ ⟨w₁, hw₁, rfl⟩ ⟨hneg_w.le, hpos.le⟩
          obtain ⟨w₀, hw₀, hfw₀⟩ := h0_mem
          exact hf_ne w₀ hw₀ hfw₀
    have hps_W : p_s ∈ W := subset_fillAwayFrom 2 O₀ (mem_connectedComponentIn hps_in_O)
    have hfps : f p_s = 0 := hps_ZB.1.2
    rcases hsign with hpos | hneg
    · have := cm1_harmonic_gt_of_frontier_ge hf (hDsub (interior_subset hx)) hnc hW_open hW_comp
        (hclW_int.trans (interior_subset.trans hDsub)) (fun w hw => (hpos w hw).le) p_s hps_W
      linarith
    · have := cm1_harmonic_lt_of_frontier_le hf (hDsub (interior_subset hx)) hnc hW_open hW_comp
        (hclW_int.trans (interior_subset.trans hDsub)) (fun w hw => (hneg w hw).le) p_s hps_W
      linarith
  -- Now construct `G(z) := f_ext(z) + I * (infDist z Wᶜ - infDist z W)` whose ONLY zero on `ℂ` is `p_star`!
  obtain ⟨r_D, hr_D_lt, hr_D_sub⟩ := exists_lt_subset_ball hDcomp.isClosed hDsub
  have hr_D_pos : 0 < r_D := by
    have h1 : dist x 0 < r_D := hr_D_sub (interior_subset hx)
    linarith [dist_nonneg (x := x) (y := (0 : ℂ))]
  let retr : ℂ → ℂ := fun z => ((max 1 (‖z‖ / r_D))⁻¹ : ℝ) • z
  have hretr_cont : Continuous retr := by
    have hne : ∀ z : ℂ, max (1 : ℝ) (‖z‖ / r_D) ≠ 0 := fun z =>
      (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne'
    exact ((continuous_const.max (continuous_norm.div_const r_D)).inv₀ hne).smul continuous_id
  have hretr_ball : ∀ z : ℂ, retr z ∈ ball (0 : ℂ) 1 := fun z => by
    rw [mem_ball, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (le_trans zero_le_one (le_max_left _ _)))]
    have hpos : 0 < max (1 : ℝ) (‖z‖ / r_D) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    rw [inv_mul_lt_iff₀ hpos, mul_one]
    by_cases h1 : ‖z‖ ≤ r_D
    · exact h1.trans_lt (hr_D_lt.trans_le (le_max_left _ _))
    · push Not at h1
      have hdiv : 1 < ‖z‖ / r_D := (one_lt_div hr_D_pos).mpr h1
      rw [max_eq_right hdiv.le]
      exact (lt_div_iff₀ hr_D_pos).mpr (by nlinarith only [hr_D_lt, h1, hr_D_pos])
  have hretr_eq : ∀ z ∈ D, retr z = z := fun z hz => by
    have hle : ‖z‖ ≤ r_D := by
      have : dist z 0 < r_D := hr_D_sub hz
      simpa [dist_zero_right] using this.le
    have hdiv : ‖z‖ / r_D ≤ 1 := (div_le_one hr_D_pos).mpr hle
    dsimp only [retr]; rw [max_eq_left hdiv, inv_one, one_smul]
  let f_ext : ℂ → ℝ := f ∘ retr
  have hf_ext_cont : Continuous f_ext :=
    (continuous_iff_continuousAt.mpr fun z => (hf (retr z) (hretr_ball z)).1.continuousAt.comp
      hretr_cont.continuousAt)
  let d_W : ℂ → ℝ := fun z => infDist z Wᶜ - infDist z W
  have hdW_cont : Continuous d_W := (continuous_infDist_pt Wᶜ).sub (continuous_infDist_pt W)
  have hW_ne : W.Nonempty := hW_conn.nonempty
  have hWc_ne : Wᶜ.Nonempty := ⟨2, hDc_sub_Wc h2_Dc⟩
  have hdW_pos : ∀ z ∈ W, 0 < d_W z := fun z hz => by
    dsimp only [d_W]
    rw [infDist_zero_of_mem hz, sub_zero]
    exact (hW_open.isClosed_compl.notMem_iff_infDist_pos hWc_ne).mp (not_not.mpr hz)
  have hdW_neg : ∀ z ∉ closure W, d_W z < 0 := fun z hz => by
    dsimp only [d_W]
    have hzWc : z ∈ Wᶜ := fun h => hz (subset_closure h)
    rw [infDist_zero_of_mem hzWc, zero_sub]
    have hpos : 0 < infDist z (closure W) :=
      (isClosed_closure.notMem_iff_infDist_pos (hW_ne.mono subset_closure)).mp hz
    rw [infDist_closure] at hpos
    linarith
  have hdW_zero : ∀ z ∈ frontier W, d_W z = 0 := fun z hz => by
    dsimp only [d_W]
    have h1 : infDist z W = 0 := by rw [← infDist_closure]; exact infDist_zero_of_mem hz.1
    have h2 : infDist z Wᶜ = 0 := infDist_zero_of_mem (hW_open.interior_eq ▸ hz.2)
    rw [h1, h2, sub_self]
  let G : ℂ → ℂ := fun z => (f_ext z : ℂ) + (d_W z : ℂ) * I
  have hGre : ∀ z, (G z).re = f_ext z := fun z => by simp [G]
  have hGim : ∀ z, (G z).im = d_W z := fun z => by simp [G]
  have hG_cont : Continuous G :=
    (Complex.continuous_ofReal.comp hf_ext_cont).add
      ((Complex.continuous_ofReal.comp hdW_cont).mul continuous_const)
  -- `G z = 0 ↔ z = p_star`!
  have hG_ne_zero : ∀ z : ℂ, z ≠ p_star → G z ≠ 0 := by
    intro z hne h0
    have hre : f_ext z = 0 := by simpa [G] using congrArg Complex.re h0
    have him : d_W z = 0 := by simpa [G] using congrArg Complex.im h0
    have hz_notW : z ∉ W := fun h => (hdW_pos z h).ne' him
    have hz_clW : z ∈ closure W := by by_contra h; exact (hdW_neg z h).ne him
    have hz_frW : z ∈ frontier W := ⟨hz_clW, by rw [hW_open.interior_eq]; exact hz_notW⟩
    have hzD : z ∈ D := interior_subset (hclW_int hz_clW)
    have hfz : f z = 0 := by rwa [show f_ext z = f z from congrArg f (hretr_eq z hzD)] at hre
    exact hne (hfrW_Z z hz_frW hfz)
  -- Local structure of `W` near `p_star = e.symm (0, v_star)`:
  let ρ_p : ℝ := min (ε / 4) (δ / 16)
  have hρp_pos : 0 < ρ_p := lt_min (by positivity) (by positivity)
  have hBp_box : ∀ u v : ℝ, |u| ≤ ρ_p → |v - v_star| ≤ ρ_p →
      (u, v) ∈ Icc (-δ) δ ×ˢ Icc (y₀ - δ) (y₀ + δ) := fun u v hu hv => by
    have hρ1 : ρ_p ≤ δ / 16 := min_le_right _ _
    have hu' := abs_le.mp hu
    have hv' := abs_le.mp hv
    dsimp only [v_star] at hv'
    rcases hs with rfl | rfl <;> exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  -- For `s * (v - v_star) > 0`, `e.symm (u, v) ∈ R_open ⊆ O₀ ⊆ W`.
  have hRopen_conn : IsPreconnected R_open :=
    ((convex_Ioo (-ε) ε).prod (by dsimp only [I_cap_open]; split_ifs <;> exact convex_Ioo _ _)).isPreconnected.image
      e.symm (e.continuousOn_symm.mono fun q hq => hIcap_tgt ⟨⟨hq.1.1.le, hq.1.2.le⟩, by
        dsimp only [I_cap_open, I_cap_closed] at hq ⊢; split_ifs at hq ⊢ <;> exact ⟨hq.2.1.le, hq.2.2.le⟩⟩)
  have hRopen_sub_W : R_open ⊆ W :=
    (hRopen_conn.subset_connectedComponentIn hps_in_R subset_union_right).trans
      (subset_fillAwayFrom 2 O₀)
  have hBp_pos_W : ∀ u v : ℝ, |u| ≤ ρ_p → |v - v_star| ≤ ρ_p → 0 < s * (v - v_star) →
      e.symm (u, v) ∈ W := by
    intro u v hu hv hpos
    apply hRopen_sub_W
    refine ⟨(u, v), ⟨⟨by linarith [(abs_le.mp hu).1, min_le_left (ε / 4) (δ / 16)],
      by linarith [(abs_le.mp hu).2, min_le_left (ε / 4) (δ / 16)]⟩, ?_⟩, rfl⟩
    dsimp only [I_cap_open, v_star] at hv hpos ⊢
    have hρ1 : ρ_p ≤ δ / 16 := min_le_right _ _
    rcases hs with rfl | rfl
    · simp only [↓reduceIte]; exact ⟨by linarith, by linarith [(abs_le.mp hv).2]⟩
    · simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte]
      exact ⟨by linarith [(abs_le.mp hv).1], by linarith⟩
  -- For `s * (v - v_star) ≤ 0`, `e.symm (u, v) ∈ Oᶜ ⊆ O₀ᶜ`; connectedness with `p_star ∈ Wᶜ` gives `⊆ Wᶜ`!
  let Bp_neg_cl : Set (ℝ × ℝ) := {q : ℝ × ℝ | |q.1| ≤ ρ_p ∧ |q.2 - v_star| ≤ ρ_p ∧ s * (q.2 - v_star) ≤ 0}
  have hBpneg_conn : IsPreconnected (e.symm '' Bp_neg_cl) := by
    have hconv : Convex ℝ Bp_neg_cl := by
      intro a ha b hb α β hα hβ hab
      refine ⟨?_, ?_, ?_⟩
      · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]
        calc |α * a.1 + β * b.1| ≤ |α * a.1| + |β * b.1| := abs_add_le _ _
          _ = α * |a.1| + β * |b.1| := by rw [abs_mul, abs_mul, abs_of_nonneg hα, abs_of_nonneg hβ]
          _ ≤ α * ρ_p + β * ρ_p := add_le_add (mul_le_mul_of_nonneg_left ha.1 hα)
              (mul_le_mul_of_nonneg_left hb.1 hβ)
          _ = ρ_p := by rw [← add_mul, hab, one_mul]
      · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]
        have hrew : α * a.2 + β * b.2 - v_star = α * (a.2 - v_star) + β * (b.2 - v_star) := by
          linear_combination v_star * hab
        rw [hrew]
        calc |α * (a.2 - v_star) + β * (b.2 - v_star)|
            ≤ |α * (a.2 - v_star)| + |β * (b.2 - v_star)| := abs_add_le _ _
          _ = α * |a.2 - v_star| + β * |b.2 - v_star| := by
              rw [abs_mul, abs_mul, abs_of_nonneg hα, abs_of_nonneg hβ]
          _ ≤ α * ρ_p + β * ρ_p := add_le_add (mul_le_mul_of_nonneg_left ha.2.1 hα)
              (mul_le_mul_of_nonneg_left hb.2.1 hβ)
          _ = ρ_p := by rw [← add_mul, hab, one_mul]
      · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]
        have hrew : s * (α * a.2 + β * b.2 - v_star) =
            α * (s * (a.2 - v_star)) + β * (s * (b.2 - v_star)) := by
          linear_combination s * v_star * hab
        rw [hrew]
        exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hα ha.2.2)
          (mul_nonpos_of_nonneg_of_nonpos hβ hb.2.2)
    exact hconv.isPreconnected.image e.symm (e.continuousOn_symm.mono fun q hq =>
      hbox_sub (hBp_box q.1 q.2 hq.1 hq.2.1))
  have hBpneg_notO : e.symm '' Bp_neg_cl ⊆ O₀ᶜ := by
    rintro _ ⟨q, hq, rfl⟩ hmemO₀
    have hmemO : e.symm q ∈ O := connectedComponentIn_subset O p_s hmemO₀
    have hq_in_B : e.symm q ∈ B_x := by
      refine ⟨q, ⟨⟨?_, ?_⟩, ?_⟩, rfl⟩
      · linarith [(abs_le.mp hq.1).1, min_le_right (ε / 4) (δ / 16)]
      · linarith [(abs_le.mp hq.1).2, min_le_right (ε / 4) (δ / 16)]
      · have hρ1 : ρ_p ≤ δ / 16 := min_le_right _ _
        dsimp only [Bp_neg_cl, v_star] at hq
        rcases hs with rfl | rfl <;> exact ⟨by linarith [(abs_le.mp hq.2.1).1], by linarith [(abs_le.mp hq.2.1).2]⟩
    rcases hmemO with hO1 | hR
    · exact hO1.2 (subset_closure hq_in_B)
    · obtain ⟨q', hq', hq'eq⟩ := hR
      have hqt : q ∈ e.target := hbox_sub (hBp_box q.1 q.2 hq.1 hq.2.1)
      have hq't : q' ∈ e.target := hIcap_tgt ⟨⟨hq'.1.1.le, hq'.1.2.le⟩, by
        dsimp only [I_cap_open, I_cap_closed] at hq' ⊢; split_ifs at hq' ⊢ <;> exact ⟨hq'.2.1.le, hq'.2.2.le⟩⟩
      have hqq' : q' = q := by
        have := congrArg e hq'eq; rwa [e.right_inv hq't, e.right_inv hqt] at this
      subst hqq'
      dsimp only [I_cap_open] at hq'
      dsimp only [Bp_neg_cl, v_star] at hq
      rcases hs with rfl | rfl
      · simp only [↓reduceIte] at hq'; linarith [hq'.2.1, hq.2.2]
      · simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte] at hq'; linarith [hq'.2.2, hq.2.2]
  have hpstar_Wc : p_star ∈ Wᶜ := hW_open.interior_eq ▸ hpstar_frW.2
  have hBpneg_sub_Wc : e.symm '' Bp_neg_cl ⊆ Wᶜ := by
    have hWc_eq : Wᶜ = connectedComponentIn O₀ᶜ (2 : ℂ) := by simp [W, fillAwayFrom]
    rw [hWc_eq]
    rw [connectedComponentIn_eq (hWc_eq ▸ hpstar_Wc)]
    exact hBpneg_conn.subset_connectedComponentIn
      ⟨(0, v_star), ⟨by simp [hρp_pos.le], by simp [hρp_pos.le], by simp⟩, rfl⟩ hBpneg_notO
  have hBp_neg_notClW : ∀ u v : ℝ, |u| < ρ_p → |v - v_star| < ρ_p → s * (v - v_star) < 0 →
      e.symm (u, v) ∉ closure W := by
    intro u v hu hv hneg hcl
    let U_loc : Set ℂ := e.source ∩ e ⁻¹' {q : ℝ × ℝ | |q.1| < ρ_p ∧ |q.2 - v_star| < ρ_p ∧ s * (q.2 - v_star) < 0}
    have hUloc_open : IsOpen U_loc :=
      e.isOpen_inter_preimage ((isOpen_lt continuous_fst.abs continuous_const).inter
        ((isOpen_lt (continuous_snd.sub continuous_const).abs continuous_const).inter
          (isOpen_lt (continuous_const.mul (continuous_snd.sub continuous_const)) continuous_const)))
    have hqt : (u, v) ∈ e.target := hbox_sub (hBp_box u v hu.le hv.le)
    have hmemU : e.symm (u, v) ∈ U_loc := ⟨e.map_target hqt, by
      show |((e (e.symm (u, v))).1)| < ρ_p ∧ |((e (e.symm (u, v))).2) - v_star| < ρ_p ∧
        s * ((e (e.symm (u, v))).2 - v_star) < 0
      rw [e.right_inv hqt]; exact ⟨hu, hv, hneg⟩⟩
    obtain ⟨y, hyU, hyW⟩ := _root_.mem_closure_iff.mp hcl U_loc hUloc_open hmemU
    have hy_in : y ∈ e.symm '' Bp_neg_cl :=
      ⟨e y, ⟨hyU.2.1.le, hyU.2.2.1.le, hyU.2.2.2.le⟩, e.left_inv hyU.1⟩
    exact hBpneg_sub_Wc hy_in hyW
  -- Small circle `γ_small : ℝ → ℂ` around `p_star` of radius `ρ_p / 2` in `e`-coordinates.
  let ρ_s : ℝ := ρ_p / 2
  have hρs_pos : 0 < ρ_s := half_pos hρp_pos
  let γ_small : ℝ → ℂ := fun t =>
    e.symm (ρ_s * Real.cos (2 * Real.pi * t), v_star + s * (ρ_s * Real.sin (2 * Real.pi * t)))
  have hγs_box : ∀ t : ℝ,
      |ρ_s * Real.cos (2 * Real.pi * t)| ≤ ρ_s ∧
      |(v_star + s * (ρ_s * Real.sin (2 * Real.pi * t))) - v_star| ≤ ρ_s := fun t => by
    have hsabs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
    refine ⟨?_, ?_⟩
    · rw [abs_mul, abs_of_pos hρs_pos]
      exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) hρs_pos.le).trans (by linarith)
    · rw [add_sub_cancel_left, abs_mul, hsabs, one_mul, abs_mul, abs_of_pos hρs_pos]
      exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) hρs_pos.le).trans (by linarith)
  have hγs_tgt : ∀ t : ℝ, (ρ_s * Real.cos (2 * Real.pi * t),
      v_star + s * (ρ_s * Real.sin (2 * Real.pi * t))) ∈ e.target := fun t =>
    hbox_sub (hBp_box _ _ ((hγs_box t).1.trans (half_le_self hρp_pos.le))
      ((hγs_box t).2.trans (half_le_self hρp_pos.le)))
  have hγs_cont : Continuous γ_small :=
    e.continuousOn_symm.comp_continuous
      ((continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).prodMk
        (continuous_const.add (continuous_const.mul
          (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))))))
      hγs_tgt
  have hγs_per : ∀ t : ℝ, γ_small (t + 1) = γ_small t := fun t => by
    dsimp only [γ_small]
    rw [mul_add, mul_one, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hγs_ne_pstar : ∀ t : ℝ, γ_small t ≠ p_star := fun t h0 => by
    have h1 := congrArg e h0
    rw [e.right_inv (hγs_tgt t),
      e.right_inv (hbox_sub (hBp_box 0 v_star (by simp [hρp_pos.le]) (by simp [hρp_pos.le])))] at h1
    have hcos : Real.cos (2 * Real.pi * t) = 0 := by
      have := congrArg Prod.fst h1; exact (mul_eq_zero.mp this).resolve_left hρs_pos.ne'
    have hsin : Real.sin (2 * Real.pi * t) = 0 := by
      have h2 := congrArg Prod.snd h1
      have h3 : s * (ρ_s * Real.sin (2 * Real.pi * t)) = 0 := by linarith
      have hsne : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
      exact (mul_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left hsne)).resolve_left hρs_pos.ne'
    have hcs := Real.cos_sq_add_sin_sq (2 * Real.pi * t)
    rw [hcos, hsin] at hcs; norm_num at hcs
  have hγs_f : ∀ t : ℝ, f_ext (γ_small t) = ρ_s * Real.cos (2 * Real.pi * t) := fun t => by
    have hinD : γ_small t ∈ D := interior_subset (hbox_int ⟨_, hBp_box _ _
      ((hγs_box t).1.trans (half_le_self hρp_pos.le))
      ((hγs_box t).2.trans (half_le_self hρp_pos.le)), rfl⟩)
    dsimp only [f_ext, Function.comp_apply]
    rw [hretr_eq _ hinD, ← he1, e.right_inv (hγs_tgt t)]
  have hγs_im_pos : ∀ t : ℝ, 0 < Real.sin (2 * Real.pi * t) → 0 < d_W (γ_small t) := fun t hsin => by
    have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
    refine hdW_pos _ (hBp_pos_W _ _ ((hγs_box t).1.trans (half_le_self hρp_pos.le))
      ((hγs_box t).2.trans (half_le_self hρp_pos.le)) ?_)
    have : s * (v_star + s * (ρ_s * Real.sin (2 * Real.pi * t)) - v_star) =
        (s * s) * (ρ_s * Real.sin (2 * Real.pi * t)) := by ring
    rw [this, hs2, one_mul]; exact mul_pos hρs_pos hsin
  have hγs_im_neg : ∀ t : ℝ, Real.sin (2 * Real.pi * t) < 0 → d_W (γ_small t) < 0 := fun t hsin => by
    have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
    refine hdW_neg _ (hBp_neg_notClW _ _ ((hγs_box t).1.trans_lt (half_lt_self hρp_pos))
      ((hγs_box t).2.trans_lt (half_lt_self hρp_pos)) ?_)
    have : s * (v_star + s * (ρ_s * Real.sin (2 * Real.pi * t)) - v_star) =
        (s * s) * (ρ_s * Real.sin (2 * Real.pi * t)) := by ring
    rw [this, hs2, one_mul]; exact mul_neg_of_pos_of_neg hρs_pos hsin
  -- Induced circle loop `g_small : OrientationCircle → ℂ`.
  let g_small : OrientationCircle → ℂ := AddCircle.liftIco 1 0 γ_small
  have hg_cont : Continuous g_small :=
    AddCircle.liftIco_zero_continuous (by simpa using (hγs_per 0).symm) hγs_cont.continuousOn
  have hg_eq : ∀ t : ℝ, g_small (t : OrientationCircle) = γ_small t := by
    intro t
    let k : ℤ := ⌊t⌋
    let u : ℝ := t - (k : ℝ)
    have hu : u ∈ Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩
    have hcoe : (t : OrientationCircle) = (u : OrientationCircle) := by
      have : t = u + (k : ℝ) := by dsimp [u]; ring
      rw [this, AddCircle.coe_add, orientationCircle_int_zero, add_zero]
    have hper_k : γ_small t = γ_small u := by
      have hp : Function.Periodic γ_small 1 := hγs_per
      have h1 := hp.int_mul k u
      simpa only [u, mul_one, sub_add_cancel] using h1
    rw [hcoe, hper_k]
    exact AddCircle.liftIco_coe_apply (by simpa using hu)
  -- Degree of `G ∘ g_small` is `+1` via `cm1_slit_halfplane_loop_degree_pos_one` on `[1/4, 3/4]`.
  have hdeg_one : HasOrientationCircleDegree
      (fun a => planeOrientationDirection (G (g_small a))) 1 := by
    refine cm1_slit_halfplane_loop_degree_pos_one (hG_cont.comp hγs_cont)
      (fun t => by show G (γ_small (t + 1)) = G (γ_small t); rw [hγs_per t]) (t₀ := 1 / 4) (t₁ := 3 / 4)
      (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ (G ∘ g_small) (fun t => by simp [hg_eq t])
    · intro t ht
      refine ⟨?_, hG_ne_zero _ (hγs_ne_pstar t)⟩
      rw [Function.comp_apply, hGre, hγs_f t]
      exact mul_nonpos_of_nonneg_of_nonpos hρs_pos.le
        (Real.cos_nonpos_of_pi_div_two_le_of_le (by nlinarith only [ht.1, Real.pi_pos])
          (by nlinarith only [ht.2, Real.pi_pos]))
    · intro t ht
      rw [Complex.mem_slitPlane_iff]
      rcases lt_or_eq_of_le ht.1 with h1 | rfl
      · rcases lt_or_eq_of_le ht.2 with h2 | rfl
        · left
          rw [Function.comp_apply, hGre, hγs_f t]
          have hcos : 0 < Real.cos (2 * Real.pi * t) := by
            have hper_c : Real.cos (2 * Real.pi * t) = Real.cos (2 * Real.pi * t - 2 * Real.pi) :=
              (Real.cos_sub_two_pi _).symm
            rw [hper_c]
            exact Real.cos_pos_of_mem_Ioo ⟨by nlinarith only [h1, Real.pi_pos], by nlinarith only [h2, Real.pi_pos]⟩
          exact mul_pos hρs_pos hcos
        · right
          rw [Function.comp_apply, hGim]
          refine (hγs_im_pos _ ?_).ne'
          rw [show 2 * Real.pi * (1 / 4 + 1 : ℝ) = Real.pi / 2 + 2 * Real.pi by ring,
            Real.sin_add_two_pi, Real.sin_pi_div_two]
          exact zero_lt_one
      · right
        rw [Function.comp_apply, hGim]
        refine (hγs_im_neg _ ?_).ne
        rw [show 2 * Real.pi * (3 / 4 : ℝ) = Real.pi / 2 + Real.pi by ring,
          Real.sin_add_pi, Real.sin_pi_div_two]
        norm_num
    · rw [Function.comp_apply, hGim]
      refine hγs_im_pos _ ?_
      rw [show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
      exact zero_lt_one
    · rw [Function.comp_apply, hGim]
      refine hγs_im_neg _ ?_
      rw [show 2 * Real.pi * (3 / 4 : ℝ) = Real.pi / 2 + Real.pi by ring,
        Real.sin_add_pi, Real.sin_pi_div_two]
      norm_num
  -- Radial homotopy out to `sphere p_star 2 ⊆ (closure W)ᶜ`, where `Im G < 0`, gives degree `0`!
  have hg_ne_p : ∀ a : OrientationCircle, g_small a ≠ p_star := fun a => by
    obtain ⟨t, rfl⟩ := Quotient.mk_surjective a; rw [hg_eq t]; exact hγs_ne_pstar t
  let H_rad : ℝ × OrientationCircle → ℂ := fun p =>
    p_star + ((1 - orientationBlend p.1) + orientationBlend p.1 * (2 / ‖g_small p.2 - p_star‖)) •
      (g_small p.2 - p_star)
  have hHrad_cont : Continuous H_rad :=
    continuous_const.add
      (((continuous_const.sub (orientationBlend_continuous.comp continuous_fst)).add
        ((orientationBlend_continuous.comp continuous_fst).mul
          (continuous_const.div ((hg_cont.comp continuous_snd).sub continuous_const).norm
            fun p => norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hg_ne_p p.2))))).smul
        ((hg_cont.comp continuous_snd).sub continuous_const))
  have hHrad_ne : ∀ p : ℝ × OrientationCircle, H_rad p ≠ p_star := fun p h0 => by
    have hsc : 0 < (1 - orientationBlend p.1) + orientationBlend p.1 * (2 / ‖g_small p.2 - p_star‖) := by
      have h01 := orientationBlend_mem p.1
      have hdiv : 0 < 2 / ‖g_small p.2 - p_star‖ :=
        div_pos two_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hg_ne_p p.2)))
      rcases eq_or_lt_of_le h01.1 with hzero | hpos
      · rw [← hzero]; linarith only []
      · have h1m : 0 ≤ 1 - orientationBlend p.1 := by linarith only [h01.2]
        nlinarith only [h1m, hpos, hdiv]
    have hsm : ((1 - orientationBlend p.1) + orientationBlend p.1 * (2 / ‖g_small p.2 - p_star‖)) •
        (g_small p.2 - p_star) = 0 := by
      have := sub_eq_zero.mpr h0; rwa [add_sub_cancel_left] at this
    rcases smul_eq_zero.mp hsm with h1 | h2
    · exact hsc.ne' h1
    · exact hg_ne_p p.2 (sub_eq_zero.mp h2)
  have hGH_dir : Continuous (fun p => planeOrientationDirection (G (H_rad p))) :=
    continuous_iff_continuousAt.mpr fun p =>
      (planeOrientationDirection_continuousAt (hG_ne_zero _ (hHrad_ne p))).comp
        (f := fun q => G (H_rad q)) (hG_cont.comp hHrad_cont).continuousAt
  have hdeg_0_far : HasOrientationCircleDegree
      (fun a => planeOrientationDirection (G (H_rad (1, a)))) 0 := by
    refine cm1_degree_zero_of_im_neg (hG_cont.comp (hHrad_cont.comp (continuous_const.prodMk continuous_id)))
      fun a => ?_
    rw [hGim]
    refine hdW_neg _ fun hcl => ?_
    have hlt1 : ‖H_rad (1, a)‖ < 1 := by
      simpa [mem_ball, dist_zero_right] using hDsub (interior_subset (hclW_int hcl))
    have hp_lt1 : ‖p_star‖ < 1 := by
      simpa [mem_ball, dist_zero_right] using hDsub (interior_subset (hbox_int ⟨_, hBp_box 0 v_star
        (by simp [hρp_pos.le]) (by simp [hρp_pos.le]), rfl⟩))
    have hnorm2 : ‖H_rad (1, a) - p_star‖ = 2 := by
      simp only [H_rad, orientationBlend_one, sub_self, zero_add, one_mul, add_sub_cancel_left,
        norm_smul, Real.norm_of_nonneg (div_nonneg zero_le_two (norm_nonneg _))]
      exact div_mul_cancel₀ 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hg_ne_p a)))
    have htri := norm_sub_le (H_rad (1, a)) p_star
    linarith
  have hdeg_0 : HasOrientationCircleDegree
      (fun a => planeOrientationDirection (G (g_small a))) 0 := by
    have h0 := hdeg_0_far.family (t := 0) hGH_dir
    have hEq0 : (fun a => planeOrientationDirection (G (H_rad (0, a)))) =
        fun a => planeOrientationDirection (G (g_small a)) := by
      funext a; simp [H_rad, orientationBlend_zero]
    rwa [hEq0] at h0
  exact zero_ne_one (hdeg_0.unique hdeg_one)

/-! ## 7. Main export: Disjoint compact connected nodal branches `σ_t, σ_b` -/

/-- **Main Nodal Disconnection Theorem (`cfix` §2.1).**
Given a harmonic function `f : ℂ → ℝ` on `ball (0 : ℂ) 1`, a closed topological disk
`D ⊂ ball (0 : ℂ) 1` with `IsPreconnected Dᶜ`, and two distinct regular zero points
`y_t, y_b ∈ interior D` (`f y_t = 0 = f y_b`, `fderiv ℝ f y_t ≠ 0`, `fderiv ℝ f y_b ≠ 0`):
constructs two **disjoint compact connected** nodal branches `σ_t, σ_b ⊆ {z ∈ D | f z = 0}`
starting at `y_t, y_b` and reaching `frontier D`, together with regular level-set boxes
`B_t, B_b` cleanly recording which half-arc of `{f = 0}` each branch follows (so any connected
smooth arc `α_t ⊆ Z` through `y_t` meets `σ_t` ONLY on its chosen half-arc and misses `σ_b`, and
symmetrically for `α_b`). -/
theorem cm1_harmonic_disjoint_nodal_branches
    {f : ℂ → ℝ} (hf : HarmonicOnNhd f (ball (0 : ℂ) 1))
    {D : Set ℂ} (hDcomp : IsCompact D) (hDsub : D ⊆ ball (0 : ℂ) 1) (hDc : IsPreconnected Dᶜ)
    (H : closedBall (0 : ℂ) 1 ≃ₜ D)
    (hH : ∀ z : closedBall (0 : ℂ) 1, z.1 ∈ ball (0 : ℂ) 1 ↔ (H z).1 ∈ interior D)
    {y_t y_b : ℂ} (hyt : y_t ∈ interior D) (hyb : y_b ∈ interior D) (hne : y_t ≠ y_b)
    (hfyt : f y_t = 0) (hfyb : f y_b = 0)
    (hnc_t : fderiv ℝ f y_t ≠ 0) (hnc_b : fderiv ℝ f y_b ≠ 0) :
    let Z : Set ℂ := {z ∈ D | f z = 0}
    ∃ (σ_t σ_b : Set ℂ),
      IsCompact σ_t ∧ IsConnected σ_t ∧ σ_t ⊆ Z ∧ y_t ∈ σ_t ∧ (σ_t ∩ frontier D).Nonempty ∧
      IsCompact σ_b ∧ IsConnected σ_b ∧ σ_b ⊆ Z ∧ y_b ∈ σ_b ∧ (σ_b ∩ frontier D).Nonempty ∧
      Disjoint σ_t σ_b ∧
      -- Opposite-arc avoidance at `y_t` and `y_b`:
      (∃ (e_t : OpenPartialHomeomorph ℂ (ℝ × ℝ)) (δ_t s_t : ℝ),
        0 < δ_t ∧ (s_t = 1 ∨ s_t = -1) ∧ y_t ∈ e_t.source ∧ (∀ w, (e_t w).1 = f w) ∧
        Icc (-δ_t) δ_t ×ˢ Icc ((e_t y_t).2 - δ_t) ((e_t y_t).2 + δ_t) ⊆ e_t.target ∧
        Disjoint σ_t (e_t.symm '' ({0} ×ˢ
          (if s_t = 1 then Ico ((e_t y_t).2 - δ_t) (e_t y_t).2
           else Ioc (e_t y_t).2 ((e_t y_t).2 + δ_t))))) ∧
      (∃ (e_b : OpenPartialHomeomorph ℂ (ℝ × ℝ)) (δ_b s_b : ℝ),
        0 < δ_b ∧ (s_b = 1 ∨ s_b = -1) ∧ y_b ∈ e_b.source ∧ (∀ w, (e_b w).1 = f w) ∧
        Icc (-δ_b) δ_b ×ˢ Icc ((e_b y_b).2 - δ_b) ((e_b y_b).2 + δ_b) ⊆ e_b.target ∧
        Disjoint σ_b (e_b.symm '' ({0} ×ˢ
          (if s_b = 1 then Ico ((e_b y_b).2 - δ_b) (e_b y_b).2
           else Ioc (e_b y_b).2 ((e_b y_b).2 + δ_b))))) := by
  intro Z
  have hZ_closed : IsClosed Z := by
    have hcontD : Continuous (fun w : D => f w.1) :=
      continuousOn_iff_continuous_domRestrict.mp fun w hw => (hf w (hDsub hw)).1.continuousAt.continuousWithinAt
    have hEq : Z = Subtype.val '' {w : D | f w.1 = 0} := by
      ext w; constructor
      · intro hw; exact ⟨⟨w, hw.1⟩, hw.2, rfl⟩
      · rintro ⟨⟨w, hwD⟩, hfw, rfl⟩; exact ⟨hwD, hfw⟩
    rw [hEq]
    have : CompactSpace D := isCompact_iff_compactSpace.mp hDcomp
    exact ((isClosed_eq hcontD continuous_const).isCompact.image continuous_subtype_val).isClosed
  -- Helper: given a regular zero point `x ∈ interior D` and a compact closed set `F_avoid` missing `x`,
  -- build a conformal regular box `B_x` missing `F_avoid`.
  have hbox_build : ∀ (x : ℂ) (hx : x ∈ interior D) (hfx : f x = 0) (hnc : fderiv ℝ f x ≠ 0)
      (F_av : Set ℂ) (hFav_cl : IsClosed F_av) (hx_not : x ∉ F_av),
      ∃ (e : OpenPartialHomeomorph ℂ (ℝ × ℝ)) (g : ℂ) (δ : ℝ),
        g ≠ 0 ∧ 0 < δ ∧ x ∈ e.source ∧ (∀ w, (e w).1 = f w) ∧
        HasFDerivAt e.symm (cm1ConformalInvCLM g) (e x) ∧
        Icc (-δ) δ ×ˢ Icc ((e x).2 - δ) ((e x).2 + δ) ⊆ e.target ∧
        e.symm '' (Icc (-δ) δ ×ˢ Icc ((e x).2 - δ) ((e x).2 + δ)) ⊆ interior D ∧
        Disjoint (e.symm '' (Icc (-δ) δ ×ˢ Icc ((e x).2 - δ) ((e x).2 + δ))) F_av := by
    intro x hx hfx hnc F_av hFav_cl hx_not
    have hsm : ContDiffAt ℝ ∞ f x :=
      (_root_.HarmonicAt.analyticAt (hf x (hDsub (interior_subset hx)))).contDiffAt
    obtain ⟨e, g, hg, hxe, he1, -, -, heinv⟩ := cm1_conformal_level_chart hsm hnc
    have hex_eq : e x = (0, (e x).2) := Prod.ext (by rw [he1 x, hfx]) rfl
    have hopen : IsOpen (e.target ∩ e.symm ⁻¹' (interior D ∩ F_avᶜ)) :=
      e.symm.isOpen_inter_preimage (isOpen_interior.inter hFav_cl.isOpen_compl)
    have hmem : e x ∈ e.target ∩ e.symm ⁻¹' (interior D ∩ F_avᶜ) := by
      refine ⟨e.map_source hxe, ?_⟩
      change e.symm (e x) ∈ interior D ∩ F_avᶜ
      rw [e.left_inv hxe]; exact ⟨hx, hx_not⟩
    obtain ⟨r, hr_pos, hr⟩ := Metric.isOpen_iff.mp hopen (e x) hmem
    refine ⟨e, g, r / 2, hg, half_pos hr_pos, hxe, he1, heinv, ?_, ?_, ?_⟩
    · intro q hq
      refine (hr ?_).1
      rw [mem_ball, hex_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
      exact max_lt ((abs_le.mpr hq.1).trans_lt (half_lt_self hr_pos))
        ((abs_le.mpr ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩).trans_lt (half_lt_self hr_pos))
    · rintro _ ⟨q, hq, rfl⟩
      refine (hr ?_).2.1
      rw [mem_ball, hex_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
      exact max_lt ((abs_le.mpr hq.1).trans_lt (half_lt_self hr_pos))
        ((abs_le.mpr ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩).trans_lt (half_lt_self hr_pos))
    · rw [Set.disjoint_left]
      rintro _ ⟨q, hq, rfl⟩
      refine (hr ?_).2.2
      rw [mem_ball, hex_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
      exact max_lt ((abs_le.mpr hq.1).trans_lt (half_lt_self hr_pos))
        ((abs_le.mpr ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩).trans_lt (half_lt_self hr_pos))
  -- Helper: assemble `σ = S_s ∪ C_s` from a box `(e, δ)` and choice `s ∈ {1, -1}`.
  have hbranch_props : ∀ (x : ℂ) (hx : x ∈ interior D) (hfx : f x = 0) (hnc : fderiv ℝ f x ≠ 0)
      (e : OpenPartialHomeomorph ℂ (ℝ × ℝ)) (g : ℂ) (δ : ℝ)
      (hg : g ≠ 0) (hδ : 0 < δ) (hxe : x ∈ e.source) (he1 : ∀ w, (e w).1 = f w)
      (heinv : HasFDerivAt e.symm (cm1ConformalInvCLM g) (e x))
      (hbox_sub : Icc (-δ) δ ×ˢ Icc ((e x).2 - δ) ((e x).2 + δ) ⊆ e.target)
      (hbox_int : e.symm '' (Icc (-δ) δ ×ˢ Icc ((e x).2 - δ) ((e x).2 + δ)) ⊆ interior D)
      (s : ℝ) (hs : s = 1 ∨ s = -1),
      let B_x := e.symm '' (Ioo (-δ) δ ×ˢ Ioo ((e x).2 - δ) ((e x).2 + δ))
      let S_s := e.symm '' ({0} ×ˢ (if s = 1 then Icc (e x).2 ((e x).2 + δ) else Icc ((e x).2 - δ) (e x).2))
      let C_s := connectedComponentIn (Z \ B_x) (e.symm (0, (e x).2 + s * δ))
      let σ := S_s ∪ C_s
      IsCompact σ ∧ IsConnected σ ∧ σ ⊆ Z ∧ x ∈ σ ∧ (σ ∩ frontier D).Nonempty ∧
      Disjoint σ (e.symm '' ({0} ×ˢ
        (if s = 1 then Ico ((e x).2 - δ) (e x).2 else Ioc (e x).2 ((e x).2 + δ)))) := by
    intro x hx hfx hnc e g δ hg hδ hxe he1 heinv hbox_sub hbox_int s hs B_x S_s C_s σ
    set y₀ : ℝ := (e x).2
    have hex_eq : e x = (0, y₀) := Prod.ext (by rw [he1 x, hfx]) rfl
    have hB_open : IsOpen B_x := by
      have hEq : B_x = e.source ∩ e ⁻¹' (Ioo (-δ) δ ×ˢ Ioo (y₀ - δ) (y₀ + δ)) := by
        ext w; constructor
        · rintro ⟨q, hq, rfl⟩
          have hqt := hbox_sub ⟨⟨hq.1.1.le, hq.1.2.le⟩, ⟨hq.2.1.le, hq.2.2.le⟩⟩
          exact ⟨e.map_target hqt,
            by show e (e.symm q) ∈ Ioo (-δ) δ ×ˢ Ioo (y₀ - δ) (y₀ + δ); rw [e.right_inv hqt]; exact hq⟩
        · rintro ⟨hws, hwe⟩; exact ⟨e w, hwe, e.left_inv hws⟩
      rw [hEq]; exact e.isOpen_inter_preimage (isOpen_Ioo.prod isOpen_Ioo)
    have hSs_box : ({0} ×ˢ (if s = 1 then Icc y₀ (y₀ + δ) else Icc (y₀ - δ) y₀)) ⊆
        Icc (-δ) δ ×ˢ Icc (y₀ - δ) (y₀ + δ) := fun q hq => by
      refine ⟨by rw [hq.1]; exact ⟨by linarith, by linarith⟩, ?_⟩
      rcases hs with rfl | rfl
      · simp only [↓reduceIte] at hq; exact ⟨by linarith [hq.2.1], hq.2.2⟩
      · simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte] at hq
        exact ⟨hq.2.1, by linarith [hq.2.2]⟩
    have hSs_comp : IsCompact S_s :=
      (isCompact_singleton.prod (by split_ifs <;> exact isCompact_Icc)).image_of_continuousOn
        (e.continuousOn_symm.mono (hSs_box.trans hbox_sub))
    have hSs_conn : IsConnected S_s := by
      have h1 : IsConnected ({(0 : ℝ)} ×ˢ (if s = 1 then Icc y₀ (y₀ + δ) else Icc (y₀ - δ) y₀)) :=
        isConnected_singleton.prod (by split_ifs <;> exact isConnected_Icc (by linarith))
      exact h1.image e.symm (e.continuousOn_symm.mono (hSs_box.trans hbox_sub))
    have hSs_Z : S_s ⊆ Z := by
      rintro _ ⟨q, hq, rfl⟩
      refine ⟨interior_subset (hbox_int ⟨q, hSs_box hq, rfl⟩), ?_⟩
      rw [← he1, e.right_inv (hbox_sub (hSs_box hq)), hq.1]
    have hx_Ss : x ∈ S_s := ⟨(0, y₀), ⟨rfl, by split_ifs <;> exact ⟨by linarith, by linarith⟩⟩,
      by rw [← hex_eq, e.left_inv hxe]⟩
    have hps_in_dom : (0, y₀ + s * δ) ∈ ({(0 : ℝ)} ×ˢ (if s = 1 then Icc y₀ (y₀ + δ) else Icc (y₀ - δ) y₀)) := by
      refine ⟨mem_singleton_iff.mpr rfl, ?_⟩
      rcases hs with rfl | rfl
      · simp only [↓reduceIte]; exact ⟨by linarith, by linarith⟩
      · simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte]; exact ⟨by linarith, by linarith⟩
    have hps_Ss : e.symm (0, y₀ + s * δ) ∈ S_s := ⟨(0, y₀ + s * δ), hps_in_dom, rfl⟩
    have hps_ZB : e.symm (0, y₀ + s * δ) ∈ Z \ B_x := by
      refine ⟨hSs_Z hps_Ss, ?_⟩
      rintro ⟨q, hq, hqeq⟩
      have hqt := hbox_sub ⟨⟨hq.1.1.le, hq.1.2.le⟩, ⟨hq.2.1.le, hq.2.2.le⟩⟩
      have h1 : q = (0, y₀ + s * δ) := by
        have := congrArg e hqeq
        rwa [e.right_inv hqt, e.right_inv (hbox_sub (hSs_box hps_in_dom))] at this
      rw [h1] at hq
      rcases hs with rfl | rfl <;> linarith [hq.2.1, hq.2.2]
    have hCs_closed : IsClosed C_s :=
      closure_eq_iff_isClosed.mp (Subset.antisymm
        (isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
          (subset_closure (mem_connectedComponentIn hps_ZB))
          (closure_minimal (connectedComponentIn_subset _ _) (hZ_closed.sdiff hB_open)))
        subset_closure)
    have hCs_comp : IsCompact C_s :=
      hDcomp.of_isClosed_subset hCs_closed ((connectedComponentIn_subset _ _).trans (sdiff_subset.trans fun _ h => h.1))
    have hCs_conn : IsConnected C_s := isConnected_connectedComponentIn_iff.mpr hps_ZB
    have hfr := cm1_harmonic_branch_hits_frontier hf hDcomp hDsub hDc H hH hx hfx hnc hg hxe he1
      heinv hδ hbox_sub hbox_int s hs
    have hdisj_pn := cm1_harmonic_branches_disjoint hf hDcomp hDsub hDc H hH hx hfx hnc hg hxe he1
      heinv hδ hbox_sub hbox_int
    refine ⟨hSs_comp.union hCs_comp,
      ⟨⟨x, Or.inl hx_Ss⟩, hSs_conn.isPreconnected.union'
        ⟨e.symm (0, y₀ + s * δ), hps_Ss, mem_connectedComponentIn hps_ZB⟩ hCs_conn.isPreconnected⟩,
      union_subset hSs_Z ((connectedComponentIn_subset _ _).trans sdiff_subset),
      Or.inl hx_Ss, hfr.mono (inter_subset_inter_left _ subset_union_right), ?_⟩
    rw [Set.disjoint_left]
    rintro _ (⟨q₁, hq₁, rfl⟩ | hwC) ⟨q₂, hq₂, heq⟩
    · have hq2_box : q₂ ∈ Icc (-δ) δ ×ˢ Icc (y₀ - δ) (y₀ + δ) := by
        refine ⟨by rw [hq₂.1]; exact ⟨by linarith, by linarith⟩, ?_⟩
        rcases hs with rfl | rfl
        · simp only [↓reduceIte] at hq₂; exact ⟨hq₂.2.1, by linarith [hq₂.2.2]⟩
        · simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte] at hq₂
          exact ⟨by linarith [hq₂.2.1], hq₂.2.2⟩
      have h1 : q₁ = q₂ := by
        have := congrArg e heq.symm
        rwa [e.right_inv (hbox_sub (hSs_box hq₁)), e.right_inv (hbox_sub hq2_box)] at this
      subst h1
      rcases hs with rfl | rfl
      · simp only [↓reduceIte] at hq₁ hq₂; linarith [hq₁.2.1, hq₂.2.2]
      · simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte] at hq₁ hq₂; linarith [hq₁.2.2, hq₂.2.1]
    · have hq2_box : q₂ ∈ Icc (-δ) δ ×ˢ Icc (y₀ - δ) (y₀ + δ) := by
        refine ⟨by rw [hq₂.1]; exact ⟨by linarith, by linarith⟩, ?_⟩
        rcases hs with rfl | rfl
        · simp only [↓reduceIte] at hq₂; exact ⟨hq₂.2.1, by linarith [hq₂.2.2]⟩
        · simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte] at hq₂
          exact ⟨by linarith [hq₂.2.1], hq₂.2.2⟩
      have hnotB := (connectedComponentIn_subset _ _ hwC).2
      rw [← heq] at hnotB hwC
      -- So `q₂.2` must be the opposite endpoint `y₀ - s * δ`!
      have hq2_opp : e.symm q₂ = e.symm (0, y₀ + (-s) * δ) := by
        congr 1; apply Prod.ext (mem_singleton_iff.mp hq₂.1)
        rcases hs with rfl | rfl
        · simp only [↓reduceIte] at hq₂
          by_contra hne'
          exact hnotB ⟨q₂, ⟨by rw [hq₂.1]; exact ⟨by linarith, by linarith⟩,
            ⟨lt_of_le_of_ne hq₂.2.1 (by intro h; exact hne' (by linarith)), by linarith [hq₂.2.2]⟩⟩, rfl⟩
        · simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte] at hq₂
          by_contra hne'
          exact hnotB ⟨q₂, ⟨by rw [hq₂.1]; exact ⟨by linarith, by linarith⟩,
            ⟨by linarith [hq₂.2.1], lt_of_le_of_ne hq₂.2.2 (by intro h; exact hne' (by linarith))⟩⟩, rfl⟩
      rw [hq2_opp] at hwC
      have hpopp_mem : e.symm (0, y₀ + (-s) * δ) ∈ Z \ B_x := connectedComponentIn_subset _ _ hwC
      rcases hs with rfl | rfl
      · have hC1 : C_s = connectedComponentIn (Z \ B_x) (e.symm (0, y₀ + δ)) := by
          dsimp [C_s]; congr 3; ring
        have hself : e.symm (0, y₀ + (-1) * δ) ∈ connectedComponentIn (Z \ B_x) (e.symm (0, y₀ - δ)) := by
          have : e.symm (0, y₀ + (-1) * δ) = e.symm (0, y₀ - δ) := by congr 2; ring
          rw [this] at hpopp_mem ⊢; exact mem_connectedComponentIn hpopp_mem
        exact Set.disjoint_left.mp hdisj_pn (hC1 ▸ hwC) hself
      · have hC1 : C_s = connectedComponentIn (Z \ B_x) (e.symm (0, y₀ - δ)) := by
          dsimp [C_s]; congr 3; ring
        have hself : e.symm (0, y₀ + -(-1) * δ) ∈ connectedComponentIn (Z \ B_x) (e.symm (0, y₀ + δ)) := by
          have : e.symm (0, y₀ + -(-1) * δ) = e.symm (0, y₀ + δ) := by congr 2; ring
          rw [this] at hpopp_mem ⊢; exact mem_connectedComponentIn hpopp_mem
        exact Set.disjoint_left.mp hdisj_pn hself (hC1 ▸ hwC)
  -- Step A: Build box at `y_t` avoiding `{y_b}`, pick `s_t ∈ {1, -1}` whose branch avoids `y_b`.
  obtain ⟨e_t, g_t, δ_t, hgt, hδt, hyte, het1, het_inv, hbox_t, hint_t, hdisj_tb⟩ :=
    hbox_build y_t hyt hfyt hnc_t {y_b} isClosed_singleton hne
  let B_t : Set ℂ := e_t.symm '' (Ioo (-δ_t) δ_t ×ˢ Ioo ((e_t y_t).2 - δ_t) ((e_t y_t).2 + δ_t))
  have hdisj_t := cm1_harmonic_branches_disjoint hf hDcomp hDsub hDc H hH hyt hfyt hnc_t hgt
    hyte het1 het_inv hδt hbox_t hint_t
  obtain ⟨s_t, hst, hyb_notCt⟩ : ∃ s_t : ℝ, (s_t = 1 ∨ s_t = -1) ∧
      y_b ∉ connectedComponentIn (Z \ B_t) (e_t.symm (0, (e_t y_t).2 + s_t * δ_t)) := by
    by_cases h1 : y_b ∈ connectedComponentIn (Z \ B_t) (e_t.symm (0, (e_t y_t).2 + δ_t))
    · refine ⟨-1, Or.inr rfl, fun h2 => Set.disjoint_left.mp hdisj_t h1 ?_⟩
      rwa [show (e_t y_t).2 + (-1) * δ_t = (e_t y_t).2 - δ_t by ring] at h2
    · refine ⟨1, Or.inl rfl, fun h2 => h1 ?_⟩
      rwa [show (e_t y_t).2 + 1 * δ_t = (e_t y_t).2 + δ_t by ring] at h2
  let S_t : Set ℂ := e_t.symm '' ({0} ×ˢ
    (if s_t = 1 then Icc (e_t y_t).2 ((e_t y_t).2 + δ_t) else Icc ((e_t y_t).2 - δ_t) (e_t y_t).2))
  let C_t : Set ℂ := connectedComponentIn (Z \ B_t) (e_t.symm (0, (e_t y_t).2 + s_t * δ_t))
  let σ_t : Set ℂ := S_t ∪ C_t
  obtain ⟨hσt_comp, hσt_conn, hσt_Z, hyt_σt, hσt_fr, hσt_opp⟩ :=
    hbranch_props y_t hyt hfyt hnc_t e_t g_t δ_t hgt hδt hyte het1 het_inv hbox_t hint_t s_t hst
  have hyb_not_σt : y_b ∉ σ_t := by
    rintro (h1 | h2)
    · refine Set.disjoint_left.mp hdisj_tb ?_ (mem_singleton y_b)
      obtain ⟨q, hq, rfl⟩ := h1
      refine ⟨q, ⟨by rw [hq.1]; exact ⟨by linarith, by linarith⟩, ?_⟩, rfl⟩
      rcases hst with rfl | rfl
      · simp only [↓reduceIte] at hq; exact ⟨by linarith [hq.2.1], hq.2.2⟩
      · simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte] at hq
        exact ⟨hq.2.1, by linarith [hq.2.2]⟩
    · exact hyb_notCt h2
  -- Step B: Build box at `y_b` avoiding `σ_t`, pick `s_b ∈ {1, -1}` whose branch avoids `σ_t`.
  obtain ⟨e_b, g_b, δ_b, hgb, hδb, hybe, heb1, heb_inv, hbox_b, hint_b, hdisj_b_σt⟩ :=
    hbox_build y_b hyb hfyb hnc_b σ_t hσt_comp.isClosed hyb_not_σt
  let B_b : Set ℂ := e_b.symm '' (Ioo (-δ_b) δ_b ×ˢ Ioo ((e_b y_b).2 - δ_b) ((e_b y_b).2 + δ_b))
  have hdisj_b := cm1_harmonic_branches_disjoint hf hDcomp hDsub hDc H hH hyb hfyb hnc_b hgb
    hybe heb1 heb_inv hδb hbox_b hint_b
  have hσt_sub_ZBb : σ_t ⊆ Z \ B_b := fun w hw =>
    ⟨hσt_Z hw, fun ⟨q, hq, hqeq⟩ => Set.disjoint_left.mp hdisj_b_σt
      ⟨q, ⟨⟨hq.1.1.le, hq.1.2.le⟩, ⟨hq.2.1.le, hq.2.2.le⟩⟩, hqeq⟩ hw⟩
  obtain ⟨s_b, hsb, hσt_disj_Cb⟩ : ∃ s_b : ℝ, (s_b = 1 ∨ s_b = -1) ∧
      Disjoint σ_t (connectedComponentIn (Z \ B_b) (e_b.symm (0, (e_b y_b).2 + s_b * δ_b))) := by
    by_cases h1 : (σ_t ∩ connectedComponentIn (Z \ B_b) (e_b.symm (0, (e_b y_b).2 + δ_b))).Nonempty
    · refine ⟨-1, Or.inr rfl, Set.disjoint_left.mpr fun w hwσ hwC => ?_⟩
      obtain ⟨w₁, hw₁σ, hw₁C⟩ := h1
      have hsub1 : σ_t ⊆ connectedComponentIn (Z \ B_b) (e_b.symm (0, (e_b y_b).2 + δ_b)) := by
        rw [connectedComponentIn_eq hw₁C]
        exact hσt_conn.isPreconnected.subset_connectedComponentIn hw₁σ hσt_sub_ZBb
      have hwC' : w ∈ connectedComponentIn (Z \ B_b) (e_b.symm (0, (e_b y_b).2 - δ_b)) := by
        rwa [show (e_b y_b).2 + (-1) * δ_b = (e_b y_b).2 - δ_b by ring] at hwC
      exact Set.disjoint_left.mp hdisj_b (hsub1 hwσ) hwC'
    · refine ⟨1, Or.inl rfl, Set.disjoint_left.mpr fun w hwσ hwC => h1 ⟨w, hwσ, ?_⟩⟩
      rwa [show (e_b y_b).2 + 1 * δ_b = (e_b y_b).2 + δ_b by ring] at hwC
  let S_b : Set ℂ := e_b.symm '' ({0} ×ˢ
    (if s_b = 1 then Icc (e_b y_b).2 ((e_b y_b).2 + δ_b) else Icc ((e_b y_b).2 - δ_b) (e_b y_b).2))
  let C_b : Set ℂ := connectedComponentIn (Z \ B_b) (e_b.symm (0, (e_b y_b).2 + s_b * δ_b))
  let σ_b : Set ℂ := S_b ∪ C_b
  obtain ⟨hσb_comp, hσb_conn, hσb_Z, hyb_σb, hσb_fr, hσb_opp⟩ :=
    hbranch_props y_b hyb hfyb hnc_b e_b g_b δ_b hgb hδb hybe heb1 heb_inv hbox_b hint_b s_b hsb
  have hσ_disj : Disjoint σ_t σ_b := by
    rw [Set.disjoint_left]
    rintro w hwσt (hwSb | hwCb)
    · refine Set.disjoint_left.mp hdisj_b_σt ?_ hwσt
      obtain ⟨q, hq, rfl⟩ := hwSb
      refine ⟨q, ⟨by rw [hq.1]; exact ⟨by linarith, by linarith⟩, ?_⟩, rfl⟩
      rcases hsb with rfl | rfl
      · simp only [↓reduceIte] at hq; exact ⟨by linarith [hq.2.1], hq.2.2⟩
      · simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte] at hq
        exact ⟨hq.2.1, by linarith [hq.2.2]⟩
    · exact Set.disjoint_left.mp hσt_disj_Cb hwσt hwCb
  exact ⟨σ_t, σ_b, hσt_comp, hσt_conn, hσt_Z, hyt_σt, hσt_fr,
    hσb_comp, hσb_conn, hσb_Z, hyb_σb, hσb_fr, hσ_disj,
    ⟨e_t, δ_t, s_t, hδt, hst, hyte, het1, hbox_t, hσt_opp⟩,
    ⟨e_b, δ_b, s_b, hδb, hsb, hybe, heb1, hbox_b, hσb_opp⟩⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm1_harmonic_branch_hits_frontier
#print axioms TwoAxisHelicoid.cm1_harmonic_disjoint_nodal_branches
