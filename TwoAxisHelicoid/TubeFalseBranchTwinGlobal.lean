import TwoAxisHelicoid.TubeFalseBranchTwinRelation

/-!
# False branch points, part 4: the twin classes have one size

branch-point-study §4.2-4.3, global part. The standing hypotheses are continuity of `X` on the
closed disk, harmonicity and conformality on the open disk `D`, nonconstancy, and

`boundary : ∀ y ∈ ∂D, ∀ z ∈ D, X y ≠ X z`,

which is what interior avoidance (IA) `X(D) ∩ γ = ∅` and the trace `X|∂D = γ ∘ σ` give.

* `tube_twin_fibre_finite`: fibres of `X` over values `X z`, `z ∈ W`, are finite: compact by
  `boundary`, discrete by local injectivity.
* `tube_twin_good_open`: `W` is open. `X(B) = X(closure B) ∖ X(∂D)` is closed off `X(∂D)`.
* `tube_twin_branch_countable`, `tube_twin_bad_countable`: `B` is countable
  (`harmonic_conformal_finite_branch_points` on an exhaustion), and so is `D ∖ W = B ∪ E`
  (the regular part of each fibre is discrete, hence countable in the Lindelöf plane).
* `tube_twin_good_preconnected`: `W` is preconnected. The disk minus a countable set is the
  image of the plane minus a countable set under `OpenPartialHomeomorph.univUnitBall`, and
  `Set.Countable.isPathConnected_compl_of_one_lt_rank`.
* `tube_twin_card_eventually`: the class size `N(z) = #{z' | z ~ z'}` is locally constant on `W`.
  Twins persist (`tube_twin_persist`), and by compactness, (IA) and the closure lemma
  `tube_twin_map_closure`, no new twins appear nearby.
* `tube_twin_card_const`: hence `N` is constant on `W`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Metric Filter Topology InnerProductSpace
open scoped Topology

/-- Local injectivity at a regular point of the open disk. -/
theorem tube_twin_local_injective_of_regular {X : ℂ → Fin 3 → ℝ}
    (harm : ∀ z ∈ ball (0:ℂ) 1, ∀ j, HarmonicAt (fun w => X w j) z) {y : ℂ}
    (hy : y ∈ ball (0:ℂ) 1) (hreg : Function.Injective (fderiv ℝ X y)) :
    ∃ U : Set ℂ, IsOpen U ∧ y ∈ U ∧ InjOn X U := by
  obtain ⟨g, U, Uo, yU, -, left⟩ :=
    tube_twin_analytic_left_inverse (tube_twin_analytic harm hy) hreg
  exact ⟨U, Uo, yU, fun a ha b hb hab => by rw [← left a ha, ← left b hb, hab]⟩

/-- **Finite fibres.** -/
theorem tube_twin_fibre_finite {X : ℂ → Fin 3 → ℝ} (cont : ContinuousOn X (closedBall 0 1))
    (harm : ∀ z ∈ ball (0:ℂ) 1, ∀ j, HarmonicAt (fun w => X w j) z)
    (boundary : ∀ y ∈ sphere (0:ℂ) 1, ∀ z ∈ ball (0:ℂ) 1, X y ≠ X z) {z : ℂ}
    (hz : z ∈ tube_twin_good X) : {y | y ∈ ball (0:ℂ) 1 ∧ X y = X z}.Finite := by
  have hF : {y | y ∈ ball (0:ℂ) 1 ∧ X y = X z} = closedBall (0:ℂ) 1 ∩ X ⁻¹' {X z} := by
    ext y
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨ball_subset_closedBall h1, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      rcases (mem_closedBall.mp h1).lt_or_eq with h | h
      · exact mem_ball.mpr h
      · exact absurd h2 (boundary y (mem_sphere.mpr h) z hz.1)
  have hcomp : IsCompact {y | y ∈ ball (0:ℂ) 1 ∧ X y = X z} := by
    rw [hF]
    exact (isCompact_closedBall _ _).of_isClosed_subset
      (cont.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_singleton)
      inter_subset_left
  apply hcomp.finite
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  intro y hy
  have hyW : y ∈ tube_twin_good X := tube_twin_good_of_eq hy.1 hz hy.2
  obtain ⟨U, Uo, yU, injU⟩ := tube_twin_local_injective harm hyW
  refine ⟨U, Uo, Subset.antisymm (fun y' hy' => ?_) (fun y' hy' => ?_)⟩
  · exact mem_singleton_iff.mpr (injU hy'.1 yU (hy'.2.2.trans hy.2.symm))
  · rw [mem_singleton_iff] at hy'
    subst hy'
    exact ⟨yU, hy⟩

/-- **`W` is open.** -/
theorem tube_twin_good_open {X : ℂ → Fin 3 → ℝ} (cont : ContinuousOn X (closedBall 0 1))
    (harm : ∀ z ∈ ball (0:ℂ) 1, ∀ j, HarmonicAt (fun w => X w j) z)
    (conf : ∀ z ∈ ball (0:ℂ) 1, ConformalCoordinateDerivatives X z)
    (nonconstant : ∃ x ∈ ball (0:ℂ) 1, ∃ y ∈ ball (0:ℂ) 1, X x ≠ X y)
    (boundary : ∀ y ∈ sphere (0:ℂ) 1, ∀ z ∈ ball (0:ℂ) 1, X y ≠ X z) :
    IsOpen (tube_twin_good X) := by
  have hreg := (harmonic_conformal_regular_locus_open_nonempty isOpen_ball
    (convex_ball (0:ℂ) 1).isPreconnected harm conf nonconstant).1
  have Bclosed : ∀ k ∈ closure (tube_twin_branch X), k ∈ ball (0:ℂ) 1 → k ∈ tube_twin_branch X := by
    intro k hk hkb
    by_contra hkB
    have hkreg : k ∈ {z | z ∈ ball (0:ℂ) 1 ∧ Function.Injective (fderiv ℝ X z)} :=
      ⟨hkb, by by_contra h; exact hkB ⟨hkb, h⟩⟩
    obtain ⟨y, hy, hyB⟩ := mem_closure_iff.mp hk _ hreg hkreg
    exact hyB.2 hy.2
  have hcl : closure (tube_twin_branch X) ⊆ closedBall (0:ℂ) 1 :=
    closure_minimal (fun z hz => ball_subset_closedBall hz.1) isClosed_closedBall
  have hK : IsCompact (X '' closure (tube_twin_branch X)) :=
    ((isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hcl).image_of_continuousOn
      (cont.mono hcl)
  have key : tube_twin_good X = ball (0:ℂ) 1 ∩ X ⁻¹' (X '' closure (tube_twin_branch X))ᶜ := by
    ext y
    constructor
    · rintro ⟨hy, hyB⟩
      refine ⟨hy, fun hmem => hyB ?_⟩
      obtain ⟨k, hk, hXk⟩ := hmem
      refine ⟨k, ?_, hXk⟩
      rcases (mem_closedBall.mp (hcl hk)).lt_or_eq with h | h
      · exact Bclosed k hk (mem_ball.mpr h)
      · exact absurd hXk (boundary k (mem_sphere.mpr h) y hy)
    · rintro ⟨hy, hyB⟩
      refine ⟨hy, fun hmem => hyB ?_⟩
      obtain ⟨k, hk, hXk⟩ := hmem
      exact ⟨k, subset_closure hk, hXk⟩
  rw [key]
  exact (cont.mono ball_subset_closedBall).isOpen_inter_preimage isOpen_ball hK.isClosed.isOpen_compl

/-- **The branch set is countable.** -/
theorem tube_twin_branch_countable {X : ℂ → Fin 3 → ℝ}
    (harm : ∀ z ∈ ball (0:ℂ) 1, ∀ j, HarmonicAt (fun w => X w j) z)
    (conf : ∀ z ∈ ball (0:ℂ) 1, ConformalCoordinateDerivatives X z)
    (nonconstant : ∃ x ∈ ball (0:ℂ) 1, ∃ y ∈ ball (0:ℂ) 1, X x ≠ X y) :
    (tube_twin_branch X).Countable := by
  have hsub : tube_twin_branch X ⊆ ⋃ n : ℕ,
      {z | z ∈ closedBall (0:ℂ) (1 - 1 / ((n:ℝ) + 1)) ∧ ¬ Function.Injective (fderiv ℝ X z)} := by
    intro z hz
    have h1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz.1
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr h1)
    refine mem_iUnion.mpr ⟨n, ?_, hz.2⟩
    rw [mem_closedBall, dist_zero_right]
    linarith
  refine Set.Countable.mono hsub (Set.countable_iUnion fun n => ?_)
  have hpos : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity
  exact (harmonic_conformal_finite_branch_points isOpen_ball (isConnected_ball one_pos) harm conf
    nonconstant (isCompact_closedBall _ _) (closedBall_subset_ball (by linarith))).countable

/-- **`D ∖ W` is countable.** -/
theorem tube_twin_bad_countable {X : ℂ → Fin 3 → ℝ}
    (harm : ∀ z ∈ ball (0:ℂ) 1, ∀ j, HarmonicAt (fun w => X w j) z)
    (conf : ∀ z ∈ ball (0:ℂ) 1, ConformalCoordinateDerivatives X z)
    (nonconstant : ∃ x ∈ ball (0:ℂ) 1, ∃ y ∈ ball (0:ℂ) 1, X x ≠ X y) :
    {z | z ∈ ball (0:ℂ) 1 ∧ z ∉ tube_twin_good X}.Countable := by
  have hB := tube_twin_branch_countable harm conf nonconstant
  have hR : ∀ b : ℂ, {y | y ∈ ball (0:ℂ) 1 ∧ X y = X b ∧ y ∉ tube_twin_branch X}.Countable := by
    intro b
    apply (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
    rw [isDiscrete_iff_forall_mem_exists_isOpen]
    intro y hy
    have hreg : Function.Injective (fderiv ℝ X y) := by
      by_contra h
      exact hy.2.2 ⟨hy.1, h⟩
    obtain ⟨U, Uo, yU, injU⟩ := tube_twin_local_injective_of_regular harm hy.1 hreg
    refine ⟨U, Uo, Subset.antisymm (fun y' hy' => ?_) (fun y' hy' => ?_)⟩
    · exact mem_singleton_iff.mpr (injU hy'.1 yU (hy'.2.2.1.trans hy.2.1.symm))
    · rw [mem_singleton_iff] at hy'
      subst hy'
      exact ⟨yU, hy⟩
  have hsub : {z | z ∈ ball (0:ℂ) 1 ∧ z ∉ tube_twin_good X} ⊆ tube_twin_branch X ∪
      ⋃ b ∈ tube_twin_branch X, {y | y ∈ ball (0:ℂ) 1 ∧ X y = X b ∧ y ∉ tube_twin_branch X} := by
    rintro z ⟨hz, hzW⟩
    have hmem : X z ∈ X '' tube_twin_branch X := by
      by_contra h
      exact hzW ⟨hz, h⟩
    obtain ⟨b, hb, hXb⟩ := hmem
    by_cases hzB : z ∈ tube_twin_branch X
    · exact Or.inl hzB
    · exact Or.inr (mem_biUnion hb ⟨hz, hXb.symm, hzB⟩)
  exact (hB.union (hB.biUnion fun b _ => hR b)).mono hsub

/-- **`W` is preconnected.** -/
theorem tube_twin_good_preconnected {X : ℂ → Fin 3 → ℝ}
    (harm : ∀ z ∈ ball (0:ℂ) 1, ∀ j, HarmonicAt (fun w => X w j) z)
    (conf : ∀ z ∈ ball (0:ℂ) 1, ConformalCoordinateDerivatives X z)
    (nonconstant : ∃ x ∈ ball (0:ℂ) 1, ∃ y ∈ ball (0:ℂ) 1, X x ≠ X y) :
    IsPreconnected (tube_twin_good X) := by
  have hSc := tube_twin_bad_countable harm conf nonconstant
  set S := {z | z ∈ ball (0:ℂ) 1 ∧ z ∉ tube_twin_good X} with hS
  let h : OpenPartialHomeomorph ℂ ℂ := OpenPartialHomeomorph.univUnitBall
  have hsrc : h.source = univ := OpenPartialHomeomorph.univUnitBall_source
  have htgt : h.target = ball (0:ℂ) 1 := OpenPartialHomeomorph.univUnitBall_target
  have hcont : Continuous h := by
    have := h.continuousOn
    rw [hsrc] at this
    exact continuousOn_univ.mp this
  have key : tube_twin_good X = h '' (h.symm '' S)ᶜ := by
    ext y
    constructor
    · intro hy
      have hyt : y ∈ h.target := by rw [htgt]; exact hy.1
      refine ⟨h.symm y, fun hmem => ?_, h.right_inv hyt⟩
      obtain ⟨s, hs, hss⟩ := hmem
      have hst : s ∈ h.target := by rw [htgt]; exact hs.1
      have hsy : s = y := by rw [← h.right_inv hst, hss, h.right_inv hyt]
      exact hs.2 (by rw [hsy]; exact hy)
    · rintro ⟨x, hx, rfl⟩
      have hxs : x ∈ h.source := by rw [hsrc]; exact mem_univ x
      have hb : h x ∈ ball (0:ℂ) 1 := by rw [← htgt]; exact h.map_source hxs
      by_contra hW
      exact hx ⟨h x, ⟨hb, hW⟩, h.left_inv hxs⟩
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    exact Nat.one_lt_ofNat
  have hpc : IsPathConnected (h.symm '' S)ᶜ :=
    (hSc.image _).isPathConnected_compl_of_one_lt_rank hrank
  rw [key]
  exact (hpc.image hcont).isConnected.isPreconnected

/-! ### The class size is locally constant -/

/-- **Local constancy of the class size.** -/
theorem tube_twin_card_eventually {X : ℂ → Fin 3 → ℝ} (cont : ContinuousOn X (closedBall 0 1))
    (harm : ∀ z ∈ ball (0:ℂ) 1, ∀ j, HarmonicAt (fun w => X w j) z)
    (boundary : ∀ y ∈ sphere (0:ℂ) 1, ∀ z ∈ ball (0:ℂ) 1, X y ≠ X z)
    (good : IsOpen (tube_twin_good X)) {z : ℂ} (hz : z ∈ tube_twin_good X) :
    ∀ᶠ y in 𝓝 z, {y' | tube_twin_rel X y y'}.ncard = {z' | tube_twin_rel X z z'}.ncard := by
  set T := {z' | tube_twin_rel X z z'} with hT
  have Tfin : T.Finite := (tube_twin_fibre_finite cont harm boundary hz).subset
    fun z' hz' => ⟨(hz'.1.value.2).1, hz'.1.value.1⟩
  have pers : ∀ z' ∈ T, ∃ τ : ℂ → ℂ, τ z = z' ∧ ContinuousAt τ z ∧
      ∀ᶠ y in 𝓝 z, tube_twin_rel X y (τ y) := fun z' hz' => tube_twin_persist harm hz'
  choose! τ τz τc τev using pers
  -- twins along the sheets
  have E1 : ∀ᶠ y in 𝓝 z, ∀ z' ∈ T, tube_twin_rel X y (τ z' y) := (Tfin.eventually_all).mpr τev
  -- distinct sheets stay distinct
  have E2 : ∀ᶠ y in 𝓝 z, ∀ z₁ ∈ T, ∀ z₂ ∈ T, z₁ ≠ z₂ → τ z₁ y ≠ τ z₂ y := by
    refine (Tfin.eventually_all).mpr fun z₁ h₁ => (Tfin.eventually_all).mpr fun z₂ h₂ => ?_
    by_cases hne : z₁ = z₂
    · exact Filter.Eventually.of_forall fun _ h => absurd hne h
    · have ht := (τc z₁ h₁).tendsto.prodMk_nhds (τc z₂ h₂).tendsto
      rw [τz z₁ h₁, τz z₂ h₂] at ht
      have hopen : IsOpen {p : ℂ × ℂ | p.1 ≠ p.2} := isOpen_ne_fun continuous_fst continuous_snd
      filter_upwards [ht (hopen.mem_nhds hne)] with y hy _
      exact hy
  -- no further twins appear
  have E3 : ∀ᶠ y in 𝓝 z, {y' | tube_twin_rel X y y'} ⊆ (fun z' => τ z' y) '' T := by
    by_contra hbad
    rw [Filter.not_eventually] at hbad
    obtain ⟨u, hu, hfreq⟩ := frequently_iff_seq_frequently.mp hbad
    obtain ⟨φ, φmono, hφ⟩ := extraction_of_frequently_atTop hfreq
    have bad : ∀ n, ∃ y', tube_twin_rel X (u (φ n)) y' ∧
        y' ∉ (fun z' => τ z' (u (φ n))) '' T := by
      intro n
      obtain ⟨y', h1, h2⟩ := Set.not_subset.mp (hφ n)
      exact ⟨y', h1, h2⟩
    choose v hv hvbad using bad
    have vball : ∀ n, v n ∈ closedBall (0:ℂ) 1 :=
      fun n => ball_subset_closedBall ((hv n).1.value.2).1
    obtain ⟨q, hqball, ψ, ψmono, hψ⟩ := (isCompact_closedBall (0:ℂ) 1).tendsto_subseq vball
    have ha_lim : Tendsto (fun n => u (φ (ψ n))) atTop (𝓝 z) :=
      hu.comp (φmono.comp ψmono).tendsto_atTop
    have hXq : X q = X z := by
      have h1 : Tendsto (fun n => X (v (ψ n))) atTop (𝓝 (X q)) :=
        (cont q hqball).tendsto.comp
          (tendsto_nhdsWithin_iff.mpr ⟨hψ, Filter.Eventually.of_forall fun n => vball _⟩)
      have h2 : Tendsto (fun n => X (u (φ (ψ n)))) atTop (𝓝 (X z)) :=
        (tube_twin_analytic harm hz.1).continuousAt.tendsto.comp ha_lim
      have h3 : (fun n => X (v (ψ n))) = fun n => X (u (φ (ψ n))) :=
        funext fun n => (hv (ψ n)).1.value.1
      rw [h3] at h1
      exact tendsto_nhds_unique h1 h2
    have hq1 : q ∈ ball (0:ℂ) 1 := by
      rcases (mem_closedBall.mp hqball).lt_or_eq with h | h
      · exact mem_ball.mpr h
      · exact absurd hXq (boundary q (mem_sphere.mpr h) z hz.1)
    have hqW : q ∈ tube_twin_good X := tube_twin_good_of_eq hq1 hz hXq
    have approx : ∀ V ∈ 𝓝 z, ∀ V' ∈ 𝓝 q, ∃ y ∈ V, ∃ y' ∈ V', tube_twin_rel X y y' := by
      intro V hV V' hV'
      obtain ⟨n, hn1, hn2⟩ := ((ha_lim.eventually hV).and (hψ.eventually hV')).exists
      exact ⟨u (φ (ψ n)), hn1, v (ψ n), hn2, hv (ψ n)⟩
    have hzq : tube_twin_rel X z q :=
      ⟨tube_twin_map_closure harm good hz hqW hXq.symm fun V hV V' hV' => by
          obtain ⟨y, hy, y', hy', h⟩ := approx V hV V' hV'
          exact ⟨y, hy, y', hy', h.1⟩,
        tube_twin_map_closure harm good hqW hz hXq fun V' hV' V hV => by
          obtain ⟨y, hy, y', hy', h⟩ := approx V hV V' hV'
          exact ⟨y', hy', y, hy, h.2⟩⟩
    have hqT : q ∈ T := hzq
    obtain ⟨O, Oo, qO, injO⟩ := tube_twin_local_injective harm hqW
    have hτa : Tendsto (fun n => τ q (u (φ (ψ n)))) atTop (𝓝 q) := by
      have := (τc q hqT).tendsto.comp ha_lim
      rwa [τz q hqT] at this
    obtain ⟨n, hn1, hn2, hn3⟩ := ((hψ.eventually (Oo.mem_nhds qO)).and
      ((hτa.eventually (Oo.mem_nhds qO)).and (ha_lim.eventually E1))).exists
    have hsame : X (v (ψ n)) = X (τ q (u (φ (ψ n)))) := by
      rw [(hv (ψ n)).1.value.1, (hn3 q hqT).1.value.1]
    have heq : v (ψ n) = τ q (u (φ (ψ n))) := injO hn1 hn2 hsame
    exact hvbad (ψ n) ⟨q, hqT, heq.symm⟩
  filter_upwards [E1, E2, E3] with y h1 h2 h3
  have himage : {y' | tube_twin_rel X y y'} = (fun z' => τ z' y) '' T :=
    Subset.antisymm h3 (by rintro _ ⟨z', hz', rfl⟩; exact h1 z' hz')
  rw [himage]
  exact Set.InjOn.ncard_image fun z₁ h₁ z₂ h₂ heq => by
    by_contra hne
    exact h2 z₁ h₁ z₂ h₂ hne heq

/-- **The class size is constant on `W`.** -/
theorem tube_twin_card_const {X : ℂ → Fin 3 → ℝ} (cont : ContinuousOn X (closedBall 0 1))
    (harm : ∀ z ∈ ball (0:ℂ) 1, ∀ j, HarmonicAt (fun w => X w j) z)
    (conf : ∀ z ∈ ball (0:ℂ) 1, ConformalCoordinateDerivatives X z)
    (nonconstant : ∃ x ∈ ball (0:ℂ) 1, ∃ y ∈ ball (0:ℂ) 1, X x ≠ X y)
    (boundary : ∀ y ∈ sphere (0:ℂ) 1, ∀ z ∈ ball (0:ℂ) 1, X y ≠ X z) {z z' : ℂ}
    (hz : z ∈ tube_twin_good X) (hz' : z' ∈ tube_twin_good X) :
    {y | tube_twin_rel X z y}.ncard = {y | tube_twin_rel X z' y}.ncard := by
  have good := tube_twin_good_open cont harm conf nonconstant boundary
  have hcont : ContinuousOn (fun y => {y' | tube_twin_rel X y y'}.ncard) (tube_twin_good X) := by
    intro y hy
    have hev := tube_twin_card_eventually cont harm boundary good hy
    exact (continuousAt_const.congr (hev.mono fun _ hh => hh.symm)).continuousWithinAt
  exact (tube_twin_good_preconnected harm conf nonconstant).constant hcont hz hz'

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.tube_twin_fibre_finite
#print axioms TwoAxisHelicoid.tube_twin_good_open
#print axioms TwoAxisHelicoid.tube_twin_branch_countable
#print axioms TwoAxisHelicoid.tube_twin_bad_countable
#print axioms TwoAxisHelicoid.tube_twin_good_preconnected
#print axioms TwoAxisHelicoid.tube_twin_card_eventually
#print axioms TwoAxisHelicoid.tube_twin_card_const
