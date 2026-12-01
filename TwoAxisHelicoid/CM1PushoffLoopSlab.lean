import TwoAxisHelicoid.CM1PushoffLoopAux

/-!
# CM I Push-off 4-Region Smooth Loop with Connected Near-Slab Arc (`Near`)

Upgrades `cm1_four_region_loop_from_nodal_branches` (`TwoAxisHelicoid.CM1PushoffLoopAux`) to track the
connected near-slab arc `[t_far, 1]` (covering `W₂ ∪ U_in ∪ W₁`, where `|x₀| ≤ a_slab - δ_slab`)
and its complementary far arc `[0, t_far]` (covering `U_out`, where `‖X‖ ≥ R_F + δ_rad`).
This supplies the exact connected boundary arc `Near ⊆ sphere 0 1` required by
`SpacerCorII31`, `SpacerLemmaII38`, and `SpacerSwept`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Function Topology Metric InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Topology
open scoped Topology ContDiff RealInnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

private theorem cm1_slab_exists_closure_thickening_subset {A O : Set ℂ}
    (hA : IsCompact A) (hO : IsOpen O) (hsub : A ⊆ O) :
    ∃ δ > 0, closure (thickening δ A) ⊆ O := by
  by_cases hAne : A.Nonempty
  · by_cases hOc : Oᶜ.Nonempty
    · have hpos : ∀ x ∈ A, 0 < infDist x Oᶜ := fun x hx =>
        (hO.isClosed_compl.notMem_iff_infDist_pos hOc).mp (not_not.mpr (hsub hx))
      obtain ⟨x₀, hx₀, hmin⟩ := hA.exists_isMinOn hAne (continuous_infDist_pt Oᶜ).continuousOn
      have hd_pos : 0 < infDist x₀ Oᶜ := hpos x₀ hx₀
      refine ⟨infDist x₀ Oᶜ / 3, by positivity, fun z hz => ?_⟩
      by_contra hzNotO
      have hinf_le : infDist z A ≤ infDist x₀ Oᶜ / 3 := by
        refine le_of_forall_pos_le_add fun ε hε => ?_
        obtain ⟨u, huB, huO⟩ := mem_closure_iff.mp hz (ball z ε) isOpen_ball (mem_ball_self hε)
        obtain ⟨a, haA, hua⟩ := mem_thickening_iff.mp huO
        have h1 : infDist z A ≤ dist z a := infDist_le_dist_of_mem haA
        have h2 : dist z a ≤ dist z u + dist u a := dist_triangle z u a
        have h3 : dist z u < ε := by rw [dist_comm]; exact mem_ball.mp huB
        linarith
      obtain ⟨a, haA, hda⟩ := hA.exists_infDist_eq_dist hAne z
      have h1 : infDist x₀ Oᶜ ≤ infDist a Oᶜ := hmin haA
      have h2 : infDist a Oᶜ ≤ dist a z := infDist_le_dist_of_mem hzNotO
      rw [dist_comm, ← hda] at h2
      linarith
    · rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hOc
      exact ⟨1, zero_lt_one, by rw [hOc]; exact subset_univ _⟩
  · rw [not_nonempty_iff_eq_empty] at hAne
    exact ⟨1, zero_lt_one, by simp [hAne]⟩

private theorem cm1_slab_exists_thickening_inter_subset {A B O : Set ℂ} {x₀ : ℂ}
    (hA : IsCompact A) (hB : IsCompact B) (hO : IsOpen O) (hx₀ : x₀ ∈ O)
    (hinter : A ∩ B ⊆ {x₀}) :
    ∃ δ > 0, closure (thickening δ A) ∩ closure (thickening δ B) ⊆ O := by
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hO x₀ hx₀
  let A' : Set ℂ := A \ ball x₀ (r / 2)
  let B' : Set ℂ := B \ ball x₀ (r / 2)
  have hA'_comp : IsCompact A' := hA.diff isOpen_ball
  have hB'_comp : IsCompact B' := hB.diff isOpen_ball
  have hdisj : Disjoint A' B' := by
    rw [Set.disjoint_left]
    intro z hzA hzB
    have hx : z = x₀ := mem_singleton_iff.mp (hinter ⟨hzA.1, hzB.1⟩)
    subst hx
    exact hzA.2 (mem_ball_self (by positivity))
  obtain ⟨d, hd_pos, hd_sub⟩ :=
    cm1_slab_exists_closure_thickening_subset hA'_comp hB'_comp.isClosed.isOpen_compl
      (Set.disjoint_left.mp hdisj)
  let δ : ℝ := min (r / 4) (d / 4)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hcl_dist : ∀ (S : Set ℂ) (hS : IsCompact S) (z : ℂ), z ∈ closure (thickening δ S) →
      ∃ s ∈ S, dist z s ≤ δ := by
    intro S hS z hz
    by_cases hSne : S.Nonempty
    · have hinf : infDist z S ≤ δ := by
        refine le_of_forall_pos_le_add fun ε hε => ?_
        obtain ⟨u, huB, huO⟩ := mem_closure_iff.mp hz (ball z ε) isOpen_ball (mem_ball_self hε)
        obtain ⟨s, hsS, hus⟩ := mem_thickening_iff.mp huO
        have h1 : infDist z S ≤ dist z s := infDist_le_dist_of_mem hsS
        have h2 : dist z s ≤ dist z u + dist u s := dist_triangle z u s
        have h3 : dist z u < ε := by rw [dist_comm]; exact mem_ball.mp huB
        linarith
      obtain ⟨s, hsS, hds⟩ := hS.exists_infDist_eq_dist hSne z
      exact ⟨s, hsS, hds ▸ hinf⟩
    · rw [not_nonempty_iff_eq_empty] at hSne; simp [hSne] at hz
  refine ⟨δ, hδ_pos, fun z ⟨hzA, hzB⟩ => ?_⟩
  obtain ⟨a, haA, hda⟩ := hcl_dist A hA z hzA
  obtain ⟨b, hbB, hdb⟩ := hcl_dist B hB z hzB
  by_cases ha_in : a ∈ ball x₀ (r / 2)
  · apply hr_sub
    rw [mem_ball] at ha_in ⊢
    have hδr : δ ≤ r / 4 := min_le_left _ _
    have htri := dist_triangle z a x₀
    linarith
  · by_cases hb_in : b ∈ ball x₀ (r / 2)
    · apply hr_sub
      rw [mem_ball] at hb_in ⊢
      have hδr : δ ≤ r / 4 := min_le_left _ _
      have htri := dist_triangle z b x₀
      linarith
    · exfalso
      have hδd : δ ≤ d / 4 := min_le_right _ _
      have hb_th : b ∈ thickening d A' := by
        refine mem_thickening_iff.mpr ⟨a, ⟨haA, ha_in⟩, ?_⟩
        have htri := dist_triangle b z a
        rw [dist_comm b z] at htri
        linarith
      exact hd_sub (subset_closure hb_th) ⟨hbB, hb_in⟩

set_option maxHeartbeats 800000 in
/-- **4-region smooth embedded loop with connected near-slab arc `[t_far, 1]` and far arc `[0, t_far]`.** -/
theorem cm1_four_region_loop_with_slab
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ}
    {R_S R_F R_F' ρ_plus H η a_slab : ℝ} (hRF_lt : R_F < R_F')
    {U : Set M} (hUmaps : MapsTo (coordinateToEuclidean ∘ Y) U (ball (0 : 𝔼) R_S))
    {W : TopologicalSpace.Opens M} (F : W ≃ₜ ball (0 : ℂ) 1)
    {Ψ_c : ℂ → Fin 3 → ℝ} {N_c : ℂ → 𝔼}
    (hW_U : (W : Set M) ⊆ U)
    (hΨc_sm : ContDiffOn ℝ ∞ Ψ_c (ball (0 : ℂ) 1))
    (hNc_sm : ContDiffOn ℝ ∞ N_c (ball (0 : ℂ) 1))
    (hΨc_inj : InjOn Ψ_c (ball (0 : ℂ) 1))
    (hΨc_prop : ∀ w (hw : w ∈ ball (0 : ℂ) 1),
      Ψ_c w = Y (F.symm ⟨w, hw⟩).1 ∧ Injective (fderiv ℝ Ψ_c w) ∧ ‖N_c w‖ = 1 ∧
      (∀ v : ℂ, ⟪N_c w, coordinateToEuclidean (fderiv ℝ Ψ_c w v)⟫ = 0) ∧
      TubeUnitNormalAt Y (F.symm ⟨w, hw⟩).1 (N_c w))
    {g hf : (Fin 3 → ℝ) → ℝ} (hg_cont : Continuous g) (hhf_cont : Continuous hf)
    {S_av : Set 𝔼} (hSav_closed : IsClosed S_av) (hSav_ball : ∀ y ∈ S_av, ‖y‖ < R_F)
    {D K_in σ_t σ_b : Set ℂ} {z_t z_b : ℂ}
    (hD_comp : IsCompact D) (hD_sub : D ⊆ ball (0 : ℂ) 1) (hfrD_conn : IsConnected (frontier D))
    (hfrD_far : ∀ z ∈ frontier D, R_F' < ‖coordinateToEuclidean (Ψ_c z)‖)
    (hKin_comp : IsCompact K_in) (hKin_conn : IsConnected K_in) (hKin_ball : K_in ⊆ ball (0 : ℂ) 1)
    (hσt_comp : IsCompact σ_t) (hσt_conn : IsConnected σ_t) (hσt_sub : σ_t ⊆ D)
    (hσb_comp : IsCompact σ_b) (hσb_conn : IsConnected σ_b) (hσb_sub : σ_b ⊆ D)
    (hσ_disj : Disjoint σ_t σ_b)
    (hzt_σt : z_t ∈ σ_t) (hzt_Kin : z_t ∈ K_in) (hσt_inter : σ_t ∩ K_in ⊆ {z_t})
    (hzb_σb : z_b ∈ σ_b) (hzb_Kin : z_b ∈ K_in) (hσb_inter : σ_b ∩ K_in ⊆ {z_b})
    (hσt_fr : (σ_t ∩ frontier D).Nonempty) (hσb_fr : (σ_b ∩ frontier D).Nonempty)
    (hhf_pos : 0 < hf (Ψ_c z_t)) (hhf_neg : hf (Ψ_c z_b) < 0)
    (hKin_good : ∀ z ∈ K_in, g (Ψ_c z) < 0 ∧ ‖coordinateToEuclidean (Ψ_c z)‖ < R_F' ∧
      |Ψ_c z 0| < a_slab ∧ coordinateToEuclidean (Ψ_c z) ∉ S_av)
    (hσ_good : ∀ z ∈ σ_t ∪ σ_b,
      ((‖spatialGraphProjection 0 1 (Ψ_c z)‖ ≤ ρ_plus ∧ |Ψ_c z 2| ≤ H + η) → hf (Ψ_c z) ≠ 0) ∧
      |Ψ_c z 0| < a_slab ∧ coordinateToEuclidean (Ψ_c z) ∉ S_av) :
    ∃ (φ n : ℂ → 𝔼) (t_far t₀ t₁ δ_g δ_sign δ_hf δ_av δ_rad δ_slab : ℝ),
      0 < t_far ∧ t_far < t₀ ∧ t₀ < t₁ ∧ t₁ < 1 ∧
      0 < δ_g ∧ 0 < δ_sign ∧ 0 < δ_hf ∧ 0 < δ_av ∧ 0 < δ_rad ∧ 0 < δ_slab ∧
      ContDiff ℝ ∞ φ ∧ ContDiff ℝ ∞ n ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, ∃ m ∈ U,
        φ z = coordinateToEuclidean (Y m) ∧ TubeUnitNormalAt Y m (n z)) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, φ z ∈ ball (0 : 𝔼) R_S) ∧
      InjOn φ (sphere (0 : ℂ) 1) ∧
      (∀ w ∈ sphere (0 : ℂ) 1, fderiv ℝ φ w (w * I) ≠ 0) ∧
      (∀ t ∈ Icc t₀ t₁, g (surfaceCartesianEquiv (φ (complexCircleTraversal t))) ≤ -δ_g) ∧
      hf (surfaceCartesianEquiv (φ (complexCircleTraversal t₀))) ≤ -δ_sign ∧
      δ_sign ≤ hf (surfaceCartesianEquiv (φ (complexCircleTraversal t₁))) ∧
      (∀ t ∈ Icc t₁ (t₀ + 1),
        (R_F + δ_rad ≤ ‖φ (complexCircleTraversal t)‖) ∨
        ((‖spatialGraphProjection 0 1 (surfaceCartesianEquiv (φ (complexCircleTraversal t)))‖ ≤ ρ_plus ∧
          |surfaceCartesianEquiv (φ (complexCircleTraversal t)) 2| ≤ H + η) →
          δ_hf ≤ |hf (surfaceCartesianEquiv (φ (complexCircleTraversal t)))|)) ∧
      (∀ t ∈ Icc t_far 1,
        |surfaceCartesianEquiv (φ (complexCircleTraversal t)) 0| ≤ a_slab - δ_slab) ∧
      (∀ t ∈ Icc 0 t_far, R_F + δ_rad ≤ ‖φ (complexCircleTraversal t)‖) ∧
      (∀ w ∈ sphere (0 : ℂ) 1, ∀ y ∈ S_av, δ_av ≤ dist (φ w) y) := by
  let X_c : ℂ → 𝔼 := fun z => coordinateToEuclidean (Ψ_c z)
  have hΨc_cont : ContinuousOn Ψ_c (ball (0 : ℂ) 1) := hΨc_sm.continuousOn
  have hopen_ball_inter : ∀ {P : (Fin 3 → ℝ) → Prop}, IsOpen {x | P x} →
      IsOpen {z : ℂ | z ∈ ball (0 : ℂ) 1 ∧ P (Ψ_c z)} := fun hP => by
    rw [isOpen_iff_mem_nhds]
    intro z ⟨hzb, hzP⟩
    exact Filter.inter_mem (isOpen_ball.mem_nhds hzb)
      ((hΨc_cont.continuousAt (isOpen_ball.mem_nhds hzb)).preimage_mem_nhds (hP.mem_nhds hzP))
  -- 1. `U_out` containing `frontier D`.
  obtain ⟨a₁, ha₁_σt, ha₁_fr⟩ := hσt_fr
  obtain ⟨a₂, ha₂_σb, ha₂_fr⟩ := hσb_fr
  let O_far : Set ℂ := {z : ℂ | z ∈ ball (0 : ℂ) 1 ∧ R_F' < ‖X_c z‖}
  have hOfar_open : IsOpen O_far :=
    hopen_ball_inter (isOpen_lt continuous_const coordinateToEuclidean.continuous.norm)
  have hfrD_sub_Ofar : frontier D ⊆ O_far := fun z hz =>
    ⟨hD_sub (hD_comp.isClosed.closure_eq ▸ frontier_subset_closure hz), hfrD_far z hz⟩
  let U_out : Set ℂ := connectedComponentIn O_far a₁
  have hUout_open : IsOpen U_out := hOfar_open.connectedComponentIn
  have hUout_sub : U_out ⊆ O_far := connectedComponentIn_subset _ _
  have hfrD_sub_Uout : frontier D ⊆ U_out :=
    hfrD_conn.isPreconnected.subset_connectedComponentIn ha₁_fr hfrD_sub_Ofar
  have ha₁_Uout : a₁ ∈ U_out := hfrD_sub_Uout ha₁_fr
  have ha₂_Uout : a₂ ∈ U_out := hfrD_sub_Uout ha₂_fr
  have hconn_out : a₁ ∈ connectedComponentIn U_out a₂ :=
    isPreconnected_connectedComponentIn.subset_connectedComponentIn ha₂_Uout Subset.rfl ha₁_Uout
  -- 2. Open neighborhoods for `K_in`, `σ_t ∪ σ_b`, disjointness, and sign separation.
  let O_in : Set ℂ := {z : ℂ | z ∈ ball (0 : ℂ) 1 ∧
    g (Ψ_c z) < 0 ∧ ‖X_c z‖ < R_F' ∧ |Ψ_c z 0| < a_slab ∧ X_c z ∉ S_av}
  have hOin_open : IsOpen O_in :=
    hopen_ball_inter ((isOpen_lt hg_cont continuous_const).inter
      ((isOpen_lt coordinateToEuclidean.continuous.norm continuous_const).inter
        ((isOpen_lt (continuous_apply 0).abs continuous_const).inter
          (hSav_closed.isOpen_compl.preimage coordinateToEuclidean.continuous))))
  obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := cm1_slab_exists_closure_thickening_subset hKin_comp hOin_open
    (fun z hz => ⟨hKin_ball hz, hKin_good z hz⟩)
  let F_box0 : Set (Fin 3 → ℝ) := {x | ‖spatialGraphProjection 0 1 x‖ ≤ ρ_plus ∧ |x 2| ≤ H + η ∧ hf x = 0}
  have hFbox0_closed : IsClosed F_box0 :=
    (isClosed_le (spatialGraphProjection 0 1).continuous.norm continuous_const).inter
      ((isClosed_le (continuous_apply 2).abs continuous_const).inter (isClosed_eq hhf_cont continuous_const))
  let O_σ : Set ℂ := {z : ℂ | z ∈ ball (0 : ℂ) 1 ∧ Ψ_c z ∉ F_box0 ∧ |Ψ_c z 0| < a_slab ∧ X_c z ∉ S_av}
  have hOσ_open : IsOpen O_σ :=
    hopen_ball_inter (hFbox0_closed.isOpen_compl.inter
      ((isOpen_lt (continuous_apply 0).abs continuous_const).inter
        (hSav_closed.isOpen_compl.preimage coordinateToEuclidean.continuous)))
  obtain ⟨δ₂, hδ₂_pos, hδ₂_sub⟩ := cm1_slab_exists_closure_thickening_subset (hσt_comp.union hσb_comp) hOσ_open
    (fun z hz => ⟨hD_sub (by rcases hz with h | h; exact hσt_sub h; exact hσb_sub h),
      fun hbox => (hσ_good z hz).1 ⟨hbox.1, hbox.2.1⟩ hbox.2.2, (hσ_good z hz).2.1, (hσ_good z hz).2.2⟩)
  obtain ⟨δ₃, hδ₃_pos, hδ₃_disj⟩ := hσ_disj.exists_thickenings hσt_comp hσb_comp.isClosed
  have hδ₃_cl : Disjoint (closure (thickening (δ₃ / 2) σ_t)) (closure (thickening (δ₃ / 2) σ_b)) := by
    have hsub : ∀ S : Set ℂ, closure (thickening (δ₃ / 2) S) ⊆ thickening δ₃ S := fun S z hz => by
      obtain ⟨u, huB, huO⟩ := mem_closure_iff.mp hz (ball z (δ₃ / 2)) isOpen_ball (mem_ball_self (by positivity))
      obtain ⟨s, hsS, hus⟩ := mem_thickening_iff.mp huO
      refine mem_thickening_iff.mpr ⟨s, hsS, ?_⟩
      have h1 : dist z u < δ₃ / 2 := by rw [dist_comm]; exact mem_ball.mp huB
      linarith [dist_triangle z u s]
    exact hδ₃_disj.mono (hsub σ_t) (hsub σ_b)
  let O_pos : Set ℂ := {z : ℂ | z ∈ ball (0 : ℂ) 1 ∧ 0 < hf (Ψ_c z)}
  let O_neg : Set ℂ := {z : ℂ | z ∈ ball (0 : ℂ) 1 ∧ hf (Ψ_c z) < 0}
  have hOpos_open : IsOpen O_pos := hopen_ball_inter (isOpen_lt continuous_const hhf_cont)
  have hOneg_open : IsOpen O_neg := hopen_ball_inter (isOpen_lt hhf_cont continuous_const)
  obtain ⟨δ₄, hδ₄_pos, hδ₄_sub⟩ := cm1_slab_exists_thickening_inter_subset hσt_comp hKin_comp hOpos_open
    ⟨hKin_ball hzt_Kin, hhf_pos⟩ hσt_inter
  obtain ⟨δ₅, hδ₅_pos, hδ₅_sub⟩ := cm1_slab_exists_thickening_inter_subset hσb_comp hKin_comp hOneg_open
    ⟨hKin_ball hzb_Kin, hhf_neg⟩ hσb_inter
  let δ : ℝ := min δ₁ (min δ₂ (min (δ₃ / 2) (min δ₄ δ₅)))
  have hδ_pos : 0 < δ := lt_min hδ₁_pos (lt_min hδ₂_pos (lt_min (by positivity) (lt_min hδ₄_pos hδ₅_pos)))
  have hδ_le1 : δ ≤ δ₁ := min_le_left _ _
  have hδ_le2 : δ ≤ δ₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_le3 : δ ≤ δ₃ / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_le4 : δ ≤ δ₄ := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδ_le5 : δ ≤ δ₅ := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  let W₁ : Set ℂ := thickening δ σ_t
  let W₂ : Set ℂ := thickening δ σ_b
  let U_in : Set ℂ := thickening δ K_in
  have hW₁_cl_sub : closure W₁ ⊆ O_σ :=
    (closure_mono ((thickening_mono hδ_le2 _).trans (thickening_subset_of_subset _ subset_union_left))).trans hδ₂_sub
  have hW₂_cl_sub : closure W₂ ⊆ O_σ :=
    (closure_mono ((thickening_mono hδ_le2 _).trans (thickening_subset_of_subset _ subset_union_right))).trans hδ₂_sub
  have hUin_cl_sub : closure U_in ⊆ O_in :=
    (closure_mono (thickening_mono hδ_le1 _)).trans hδ₁_sub
  have hW_disj : Disjoint (closure W₁) (closure W₂) :=
    hδ₃_cl.mono (closure_mono (thickening_mono hδ_le3 _)) (closure_mono (thickening_mono hδ_le3 _))
  have hU_disj : Disjoint (closure U_in) (closure U_out) := by
    rw [Set.disjoint_left]
    intro z hzIn hzOut
    have h1 := hUin_cl_sub hzIn
    have hcont_at : ContinuousAt (fun w => ‖X_c w‖) z :=
      (coordinateToEuclidean.continuous.norm.comp_continuousOn hΨc_cont).continuousAt
        (isOpen_ball.mem_nhds h1.1)
    have hnhd : {w | ‖X_c w‖ < R_F'} ∈ 𝓝 z := hcont_at.preimage_mem_nhds (isOpen_Iio.mem_nhds h1.2.2.1)
    obtain ⟨w, hw_lt, hw_out⟩ := mem_closure_iff_nhds.mp hzOut _ hnhd
    have hw_lt' : ‖X_c w‖ < R_F' := hw_lt
    have hw_gt : R_F' < ‖X_c w‖ := (hUout_sub hw_out).2
    linarith
  -- 3. Smooth embedded loop via `otherHalf_four_region_smooth_loop` and reversal `c(t) = γ(1 - t)`.
  obtain ⟨γ, t₁, t₂, t₃, ht₁_pos, ht₁₂, ht₂₃, ht₃_lt1, hγ_sm, hγ_per, hγ_inj, hγ_imm,
      hγ_W1, hγ_Uin, hγ_W2, hγ_Uout, hγ_all⟩ :=
    otherHalf_four_region_smooth_loop isOpen_thickening isOpen_thickening isOpen_thickening hUout_open
      (cm1_thickening_isPreconnected hσt_conn hδ_pos) (cm1_thickening_isPreconnected hσb_conn hδ_pos)
      hW_disj hU_disj
      ⟨self_subset_thickening hδ_pos _ hzt_σt, self_subset_thickening hδ_pos _ hzt_Kin⟩
      ⟨self_subset_thickening hδ_pos _ hzb_σb, self_subset_thickening hδ_pos _ hzb_Kin⟩
      ((cm1_thickening_isPreconnected hKin_conn hδ_pos).subset_connectedComponentIn
        (self_subset_thickening hδ_pos _ hzt_Kin) Subset.rfl (self_subset_thickening hδ_pos _ hzb_Kin))
      ⟨self_subset_thickening hδ_pos _ ha₁_σt, ha₁_Uout⟩
      ⟨self_subset_thickening hδ_pos _ ha₂_σb, ha₂_Uout⟩
      hconn_out
  let c : ℝ → ℂ := fun t => γ (1 - t)
  have hc_sm : ContDiff ℝ ∞ c := hγ_sm.comp (contDiff_const.sub contDiff_id)
  have hc_per : ∀ t : ℝ, c (t + 1) = c t := fun t => by
    dsimp only [c]
    have h1 : 1 - t = (1 - (t + 1)) + 1 := by ring
    conv_rhs => rw [h1]
    exact (hγ_per _).symm
  have hc_ball : ∀ t : ℝ, c t ∈ ball (0 : ℂ) 1 := fun t => by
    rcases hγ_all (1 - t) with ((h | h) | h) | h
    · exact (hW₁_cl_sub (subset_closure h)).1
    · exact (hUin_cl_sub (subset_closure h)).1
    · exact (hW₂_cl_sub (subset_closure h)).1
    · exact (hUout_sub h).1
  have hc_inj : InjOn c (Ico (0 : ℝ) 1) := by
    intro s₁ hs₁ s₂ hs₂ heq
    dsimp only [c] at heq
    by_cases h1 : s₁ = 0
    · by_cases h2 : s₂ = 0
      · rw [h1, h2]
      · exfalso
        have h2pos : 0 < s₂ := lt_of_le_of_ne hs₂.1 (Ne.symm h2)
        have h0eq : γ (1 - s₁) = γ 0 := by rw [h1, sub_zero]; simpa only [zero_add] using hγ_per 0
        rw [h0eq] at heq
        have hmem : 1 - s₂ ∈ Ico (0 : ℝ) 1 := ⟨by linarith [hs₂.2], by linarith⟩
        have := hγ_inj ⟨le_rfl, zero_lt_one⟩ hmem heq
        linarith [hs₂.2]
    · by_cases h2 : s₂ = 0
      · exfalso
        have h1pos : 0 < s₁ := lt_of_le_of_ne hs₁.1 (Ne.symm h1)
        have h0eq : γ (1 - s₂) = γ 0 := by rw [h2, sub_zero]; simpa only [zero_add] using hγ_per 0
        rw [h0eq] at heq
        have hmem : 1 - s₁ ∈ Ico (0 : ℝ) 1 := ⟨by linarith [hs₁.2], by linarith⟩
        have := hγ_inj hmem ⟨le_rfl, zero_lt_one⟩ heq
        linarith [hs₁.2]
      · have h1pos : 0 < s₁ := lt_of_le_of_ne hs₁.1 (Ne.symm h1)
        have h2pos : 0 < s₂ := lt_of_le_of_ne hs₂.1 (Ne.symm h2)
        have := hγ_inj ⟨by linarith [hs₁.2], by linarith⟩ ⟨by linarith [hs₂.2], by linarith⟩ heq
        linarith
  have hc_imm : ∀ t : ℝ, deriv c t ≠ 0 := fun t => by
    have h1 : HasDerivAt c ((-1 : ℝ) • deriv γ (1 - t)) t :=
      HasDerivAt.scomp t ((hγ_sm.contDiffAt.differentiableAt (by simp)).hasDerivAt)
        ((hasDerivAt_id' t).const_sub 1)
    rw [h1.deriv]; simp [hγ_imm (1 - t)]
  -- 4. Build `(φ, n)` via `otherHalf_smooth_disk_from_embedded_loop`.
  obtain ⟨φ, n, hφ_sm, hn_sm, hφ_surf, hφ_bd, _, hφ_inj, hφ_imm⟩ :=
    otherHalf_smooth_disk_from_embedded_loop F hΨc_sm hNc_sm hΨc_inj hΨc_prop
      hc_sm hc_per hc_ball hc_inj hc_imm 1 (Or.inl rfl)
  have hφ_trav : ∀ t : ℝ, φ (complexCircleTraversal t) = X_c (c t) := fun t => by
    have h1 := hφ_bd (2 * Real.pi * t)
    have hdiv : 2 * Real.pi * t / (2 * Real.pi) = t := mul_div_cancel_left₀ t (by positivity)
    rw [hdiv] at h1
    simpa only [complexCircleTraversal, circleMap, zero_add, Complex.ofReal_one, one_mul] using h1
  have hφ_cart : ∀ t : ℝ, surfaceCartesianEquiv (φ (complexCircleTraversal t)) = Ψ_c (c t) := fun t => by
    rw [hφ_trav t]; exact surfaceCartesian_toEuclidean _
  -- 5. Extract all 6 positive margins on `[t_far, t₀', t₁', 1]`.
  let t_far : ℝ := 1 - t₃
  let t₀' : ℝ := 1 - t₂
  let t₁' : ℝ := 1 - t₁
  have htfar_pos : 0 < t_far := by dsimp [t_far]; linarith
  have htfar_t0 : t_far < t₀' := by dsimp [t_far, t₀']; linarith
  have ht01' : t₀' < t₁' := by dsimp [t₀', t₁']; linarith
  have ht1'_lt1 : t₁' < 1 := by dsimp [t₁']; linarith
  have hΨc_c_cont : Continuous (fun t => Ψ_c (c t)) := by
    rw [continuous_iff_continuousAt]; intro t
    exact (hΨc_cont.continuousAt (isOpen_ball.mem_nhds (hc_ball t))).comp hc_sm.continuous.continuousAt
  -- Margin `δ_g` on `[t₀', t₁']`.
  have hg_neg_Icc : ∀ t ∈ Icc t₀' t₁', g (Ψ_c (c t)) < 0 := fun t ht =>
    (hUin_cl_sub (subset_closure (hγ_Uin (1 - t) ⟨by dsimp [t₁'] at ht; linarith [ht.2],
      by dsimp [t₀'] at ht; linarith [ht.1]⟩))).2.1
  obtain ⟨t_gmax, ht_gmax, hg_max⟩ := isCompact_Icc.exists_isMaxOn ⟨t₀', left_mem_Icc.mpr ht01'.le⟩
    (hg_cont.comp hΨc_c_cont).continuousOn
  let δ_g : ℝ := -(g (Ψ_c (c t_gmax)))
  have hδg_pos : 0 < δ_g := neg_pos.mpr (hg_neg_Icc t_gmax ht_gmax)
  -- Margin `δ_sign` at `t₀'` and `t₁'`.
  have hct0'_neg : hf (Ψ_c (c t₀')) < 0 := by
    have hW2 : c t₀' ∈ W₂ := by
      dsimp only [c, t₀']; rw [sub_sub_cancel]; exact hγ_W2 t₂ ⟨le_rfl, ht₂₃.le⟩
    have hUin : c t₀' ∈ U_in := by
      dsimp only [c, t₀']; rw [sub_sub_cancel]; exact hγ_Uin t₂ ⟨ht₁₂.le, le_rfl⟩
    exact (hδ₅_sub ⟨closure_mono (thickening_mono hδ_le5 _) (subset_closure hW2),
      closure_mono (thickening_mono hδ_le5 _) (subset_closure hUin)⟩).2
  have hct1'_pos : 0 < hf (Ψ_c (c t₁')) := by
    have hW1 : c t₁' ∈ W₁ := by
      dsimp only [c, t₁']; rw [sub_sub_cancel]; exact hγ_W1 t₁ ⟨ht₁_pos.le, le_rfl⟩
    have hUin : c t₁' ∈ U_in := by
      dsimp only [c, t₁']; rw [sub_sub_cancel]; exact hγ_Uin t₁ ⟨le_rfl, ht₁₂.le⟩
    exact (hδ₄_sub ⟨closure_mono (thickening_mono hδ_le4 _) (subset_closure hW1),
      closure_mono (thickening_mono hδ_le4 _) (subset_closure hUin)⟩).2
  let δ_sign : ℝ := min (hf (Ψ_c (c t₁'))) (-hf (Ψ_c (c t₀')))
  have hδsign_pos : 0 < δ_sign := lt_min hct1'_pos (neg_pos.mpr hct0'_neg)
  -- Margin `δ_slab` on `[t_far, 1]`.
  have hslab_lt : ∀ t ∈ Icc t_far 1, |Ψ_c (c t) 0| < a_slab := by
    intro t ht
    have h1mt : 1 - t ∈ Icc (0 : ℝ) t₃ := ⟨by linarith [ht.2], by dsimp [t_far] at ht; linarith [ht.1]⟩
    by_cases h1 : 1 - t ≤ t₁
    · exact (hW₁_cl_sub (subset_closure (hγ_W1 (1 - t) ⟨h1mt.1, h1⟩))).2.2.1
    · by_cases h2 : 1 - t ≤ t₂
      · exact (hUin_cl_sub (subset_closure (hγ_Uin (1 - t) ⟨by linarith, h2⟩))).2.2.2.1
      · exact (hW₂_cl_sub (subset_closure (hγ_W2 (1 - t) ⟨by linarith, h1mt.2⟩))).2.2.1
  obtain ⟨t_smax, ht_smax, hs_max⟩ := (isCompact_Icc (a := t_far) (b := 1)).exists_isMaxOn
    ⟨t_far, left_mem_Icc.mpr (by linarith)⟩ (((continuous_apply 0).comp hΨc_c_cont).abs).continuousOn
  let δ_slab : ℝ := a_slab - |Ψ_c (c t_smax) 0|
  have hδslab_pos : 0 < δ_slab := sub_pos.mpr (hslab_lt t_smax ht_smax)
  -- Margin `δ_rad` and `δ_hf` on `[t₁', t₀' + 1]`.
  let δ_rad : ℝ := (R_F' - R_F) / 2
  have hδrad_pos : 0 < δ_rad := by dsimp [δ_rad]; linarith
  have houter_split : ∀ t ∈ Icc t₁' (t₀' + 1), c t ∈ U_out ∨ c t ∈ W₁ ∪ W₂ := by
    intro t ht
    by_cases hle1 : t ≤ 1
    · have h1mt : 1 - t ∈ Icc (0 : ℝ) t₁ := ⟨by linarith, by dsimp [t₁'] at ht; linarith [ht.1]⟩
      exact Or.inr (Or.inl (hγ_W1 (1 - t) h1mt))
    · push Not at hle1
      have hper_eq : c t = γ (2 - t) := by
        dsimp only [c]; rw [show 2 - t = (1 - t) + 1 by ring, hγ_per]
      rw [hper_eq]
      by_cases hle : 2 - t ≤ t₃
      · exact Or.inr (Or.inr (hγ_W2 (2 - t) ⟨by dsimp [t₀'] at ht; linarith [ht.2], hle⟩))
      · exact Or.inl (hγ_Uout (2 - t) ⟨by linarith, by linarith⟩)
  let K_box_t : Set ℝ := {t ∈ Icc t₁' (t₀' + 1) |
    c t ∈ closure W₁ ∪ closure W₂ ∧
    ‖spatialGraphProjection 0 1 (Ψ_c (c t))‖ ≤ ρ_plus ∧ |Ψ_c (c t) 2| ≤ H + η}
  have hKboxt_comp : IsCompact K_box_t := by
    refine isCompact_Icc.of_isClosed_subset ?_ (fun _ h => h.1)
    exact isClosed_Icc.inter
      (((isClosed_closure.union isClosed_closure).preimage hc_sm.continuous).inter
        ((isClosed_le ((spatialGraphProjection 0 1).continuous.norm.comp hΨc_c_cont) continuous_const).inter
          (isClosed_le (((continuous_apply 2).comp hΨc_c_cont).abs) continuous_const)))
  have hδhf_ex : ∃ δ_hf > 0, ∀ t ∈ K_box_t, δ_hf ≤ |hf (Ψ_c (c t))| := by
    by_cases hne : K_box_t.Nonempty
    · obtain ⟨t_m, ht_m, hmin⟩ := hKboxt_comp.exists_isMinOn hne (hhf_cont.comp hΨc_c_cont).abs.continuousOn
      have hnz : hf (Ψ_c (c t_m)) ≠ 0 := by
        intro h0
        have hO : c t_m ∈ O_σ := by
          rcases ht_m.2.1 with h | h; exact hW₁_cl_sub h; exact hW₂_cl_sub h
        exact hO.2.1 ⟨ht_m.2.2.1, ht_m.2.2.2, h0⟩
      exact ⟨|hf (Ψ_c (c t_m))|, abs_pos.mpr hnz, fun t ht => hmin ht⟩
    · exact ⟨1, zero_lt_one, fun t ht => absurd ⟨t, ht⟩ hne⟩
  obtain ⟨δ_hf, hδhf_pos, hδhf⟩ := hδhf_ex
  -- Avoidance margin `δ_av` on `sphere (0 : ℂ) 1`.
  have hφ_notSav : ∀ w ∈ sphere (0 : ℂ) 1, φ w ∉ S_av := by
    intro w hw
    have hw_eq : w = Complex.exp ((Complex.arg w : ℂ) * I) := by
      have h1 := Complex.norm_mul_exp_arg_mul_I w
      rw [mem_sphere_zero_iff_norm.mp hw, Complex.ofReal_one, one_mul] at h1
      exact h1.symm
    rw [hw_eq, hφ_bd]
    rcases hγ_all (1 - Complex.arg w / (2 * Real.pi)) with ((h | h) | h) | h
    · exact (hW₁_cl_sub (subset_closure h)).2.2.2
    · exact (hUin_cl_sub (subset_closure h)).2.2.2.2
    · exact (hW₂_cl_sub (subset_closure h)).2.2.2
    · intro hmem
      have h1 := (hUout_sub h).2
      have h2 := hSav_ball _ hmem
      linarith
  have hδav_ex : ∃ δ_av > 0, ∀ w ∈ sphere (0 : ℂ) 1, ∀ y ∈ S_av, δ_av ≤ dist (φ w) y := by
    by_cases hSne : S_av.Nonempty
    · obtain ⟨w₀, hw₀, hmin⟩ := (isCompact_sphere (0 : ℂ) 1).exists_isMinOn ⟨1, by simp⟩
        ((continuous_infDist_pt S_av).comp hφ_sm.continuous).continuousOn
      have hpos : 0 < infDist (φ w₀) S_av :=
        (hSav_closed.notMem_iff_infDist_pos hSne).mp (hφ_notSav w₀ hw₀)
      exact ⟨infDist (φ w₀) S_av, hpos, fun w hw y hy =>
        (hmin hw).trans (infDist_le_dist_of_mem hy)⟩
    · rw [not_nonempty_iff_eq_empty] at hSne
      exact ⟨1, zero_lt_one, fun _ _ y hy => by rw [hSne] at hy; exact absurd hy (notMem_empty y)⟩
  obtain ⟨δ_av, hδav_pos, hδav⟩ := hδav_ex
  refine ⟨φ, n, t_far, t₀', t₁', δ_g, δ_sign, δ_hf, δ_av, δ_rad, δ_slab,
    htfar_pos, htfar_t0, ht01', ht1'_lt1,
    hδg_pos, hδsign_pos, hδhf_pos, hδav_pos, hδrad_pos, hδslab_pos,
    hφ_sm, hn_sm, ?_, ?_, hφ_inj, hφ_imm, ?_, ?_, ?_, ?_, ?_, ?_, hδav⟩
  · intro z hz; obtain ⟨m, hmW, h1, h2⟩ := hφ_surf z hz; exact ⟨m, hW_U hmW, h1, h2⟩
  · intro z hz; obtain ⟨m, hmW, h1, _⟩ := hφ_surf z hz; rw [h1]; exact hUmaps (hW_U hmW)
  · intro t ht; rw [hφ_cart t]; have hle : g (Ψ_c (c t)) ≤ g (Ψ_c (c t_gmax)) := hg_max ht
    dsimp only [δ_g]; linarith
  · rw [hφ_cart t₀']; have := min_le_right (hf (Ψ_c (c t₁'))) (-hf (Ψ_c (c t₀')))
    dsimp only [δ_sign]; linarith
  · rw [hφ_cart t₁']; exact min_le_left _ _
  · intro t ht
    rcases houter_split t ht with hOut | hW12
    · left; rw [hφ_trav t]; have := (hUout_sub hOut).2; dsimp only [δ_rad]; linarith
    · right; intro hbox; rw [hφ_cart t] at hbox ⊢
      refine hδhf t ⟨ht, ?_, hbox.1, hbox.2⟩
      rcases hW12 with h | h; exact Or.inl (subset_closure h); exact Or.inr (subset_closure h)
  · intro t ht; rw [hφ_cart t]; have hle : |Ψ_c (c t) 0| ≤ |Ψ_c (c t_smax) 0| := hs_max ht
    dsimp only [δ_slab]; linarith
  · intro t ht
    rw [hφ_trav t]
    have hU : c t ∈ U_out := hγ_Uout (1 - t) ⟨by dsimp [t_far] at ht; linarith [ht.2], by linarith [ht.1]⟩
    have := (hUout_sub hU).2; dsimp only [δ_rad]; linarith

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm1_four_region_loop_with_slab
