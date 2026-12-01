import TwoAxisHelicoid.ProvedPlanarSchoenflies
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Analysis.Normed.Module.Connected

/-!
# CM II Lemma 1.10, topology T5: the level circle bounds a Jordan domain

CM II, proof of Lemma 1.10 (`external-search/colding-minicozzi-multivalued-graphs.txt`, p. 4):
"these circles bound disks in `B_{8s}`". Let `Γ : ℝ → ℂ` be continuous and `2π`-periodic with
`f (Γ t) = r e^{it}` for a map `f` continuous on `range Γ`.

* `lemma110_top_circle_homeomorph`: `f` maps `Γ₀ = range Γ` homeomorphically onto the circle of
  radius `r` (continuous bijection from a compact space).
* `lemma110_top_circle_embedding`: hence `Γ₀` is the image of an embedding of the unit circle.
* `lemma110_top_jordan_domain`: by the planar Schönflies theorem (`proved_planar_schoenflies`)
  there is a homeomorphism `H` of the plane with `H(Γ₀) = S¹`; `Ω = H⁻¹(D)` is a bounded Jordan
  domain with `∂Ω = Γ₀`, and every connected set missing `Γ₀` lies in `Ω` or misses `closure Ω`.
* `lemma110_top_domain_subset_ball`: if `Γ₀ ⊆ D_R` then `closure Ω ⊆ D_R`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Topology Metric Complex

/-- **The level circle projects homeomorphically onto the circle.** -/
theorem lemma110_top_circle_homeomorph {Γ : ℝ → ℂ} (continuousΓ : Continuous Γ)
    (periodic : Periodic Γ (2 * Real.pi)) {φ : ℂ → ℂ} (continuousφ : ContinuousOn φ (range Γ))
    {r : ℝ} (positive : 0 < r) (lift : ∀ t, φ (Γ t) = circleMap 0 r t) :
    ∃ h : range Γ ≃ₜ sphere (0:ℂ) r, ∀ z, (h z : ℂ) = φ z := by
  have _ : CompactSpace (range Γ) := isCompact_iff_compactSpace.mp
    (periodic.compact_of_continuous Real.two_pi_pos.ne' continuousΓ)
  have mem : ∀ z ∈ range Γ, φ z ∈ sphere (0:ℂ) r := by
    rintro _ ⟨t, rfl⟩
    rw [lift]
    exact circleMap_mem_sphere 0 positive.le t
  let g : range Γ → sphere (0:ℂ) r := fun z => ⟨φ z, mem z z.2⟩
  have continuousG : Continuous g :=
    (continuousOn_iff_continuous_domRestrict.mp continuousφ).subtype_mk _
  have injectiveG : Injective g := by
    rintro ⟨_, t₁, rfl⟩ ⟨_, t₂, rfl⟩ h
    have h' : circleMap 0 r t₁ = circleMap 0 r t₂ := by
      rw [← lift, ← lift]
      exact congrArg Subtype.val h
    obtain ⟨n, hn⟩ := (circleMap_eq_circleMap_iff 0 positive.ne').mp h'
    have real : t₁ = t₂ + n * (2 * Real.pi) := by
      have hI : ((t₁ : ℝ) : ℂ) * I = ((t₂ + n * (2 * Real.pi) : ℝ) : ℂ) * I := by
        rw [hn]
        push_cast
        ring
      exact_mod_cast mul_right_cancel₀ I_ne_zero hI
    apply Subtype.ext
    show Γ t₁ = Γ t₂
    rw [real]
    exact (periodic.int_mul n) t₂
  have surjectiveG : Surjective g := by
    intro w
    refine ⟨⟨Γ (arg w), arg w, rfl⟩, Subtype.ext ?_⟩
    show φ (Γ (arg w)) = w
    have hw : ‖(w : ℂ)‖ = r := mem_sphere_zero_iff_norm.mp w.2
    have polar := norm_mul_exp_arg_mul_I (w : ℂ)
    rw [hw] at polar
    rw [lift, circleMap_zero]
    exact polar
  exact ⟨continuousG.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g ⟨injectiveG, surjectiveG⟩),
    fun _ => rfl⟩

/-- **The level circle is an embedded circle.** -/
theorem lemma110_top_circle_embedding {Γ : ℝ → ℂ} (continuousΓ : Continuous Γ)
    (periodic : Periodic Γ (2 * Real.pi)) {φ : ℂ → ℂ} (continuousφ : ContinuousOn φ (range Γ))
    {r : ℝ} (positive : 0 < r) (lift : ∀ t, φ (Γ t) = circleMap 0 r t) :
    ∃ γ : sphere (0:ℂ) 1 → ℂ, IsEmbedding γ ∧ range γ = range Γ := by
  obtain ⟨h, -⟩ := lemma110_top_circle_homeomorph continuousΓ periodic continuousφ positive lift
  have hr : (r : ℂ) ≠ 0 := by exact_mod_cast positive.ne'
  have scale : ∀ u : sphere (0:ℂ) 1, (r : ℂ) * u ∈ sphere (0:ℂ) r := by
    intro u
    rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos positive, mem_sphere_zero_iff_norm.mp u.2, mul_one]
  let γ : sphere (0:ℂ) 1 → ℂ := fun u => (h.symm ⟨r * u, scale u⟩ : ℂ)
  have continuousγ : Continuous γ :=
    continuous_subtype_val.comp (h.symm.continuous.comp
      ((continuous_const.mul continuous_subtype_val).subtype_mk _))
  have injectiveγ : Injective γ := by
    intro u v huv
    have h₁ := h.symm.injective (Subtype.val_injective huv)
    have h₂ : (r : ℂ) * u = r * v := congrArg Subtype.val h₁
    exact Subtype.ext (mul_left_cancel₀ hr h₂)
  refine ⟨γ, (continuousγ.isClosedEmbedding injectiveγ).isEmbedding, ?_⟩
  ext z
  constructor
  · rintro ⟨u, rfl⟩
    exact (h.symm ⟨r * u, scale u⟩).2
  · intro hz
    let w := h ⟨z, hz⟩
    have hw : ‖(w : ℂ)‖ = r := mem_sphere_zero_iff_norm.mp w.2
    have unit : (w : ℂ) / r ∈ sphere (0:ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_div, hw, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos positive, div_self positive.ne']
    refine ⟨⟨(w : ℂ) / r, unit⟩, ?_⟩
    have back : (⟨(r : ℂ) * ((w : ℂ) / r), scale ⟨_, unit⟩⟩ : sphere (0:ℂ) r) = w := by
      apply Subtype.ext
      show (r : ℂ) * ((w : ℂ) / r) = w
      field_simp
    show (h.symm ⟨(r : ℂ) * ((w : ℂ) / r), scale ⟨_, unit⟩⟩ : ℂ) = z
    rw [back]
    show (h.symm (h ⟨z, hz⟩) : ℂ) = z
    rw [h.symm_apply_apply]

/-- **The level circle bounds a Jordan domain** (planar Schönflies). -/
theorem lemma110_top_jordan_domain {Γ : ℝ → ℂ} (continuousΓ : Continuous Γ)
    (periodic : Periodic Γ (2 * Real.pi)) {φ : ℂ → ℂ} (continuousφ : ContinuousOn φ (range Γ))
    {r : ℝ} (positive : 0 < r) (lift : ∀ t, φ (Γ t) = circleMap 0 r t) :
    ∃ Ω : Set ℂ, (∃ H : ℂ ≃ₜ ℂ, H '' Ω = ball 0 1 ∧ H '' range Γ = sphere 0 1) ∧
      IsOpen Ω ∧ IsConnected Ω ∧ IsCompact (closure Ω) ∧ frontier Ω = range Γ ∧
      closure Ω = Ω ∪ range Γ ∧
      ∀ S : Set ℂ, IsPreconnected S → Disjoint S (range Γ) → S ⊆ Ω ∨ Disjoint S (closure Ω) := by
  obtain ⟨γ, embedding, rangeγ⟩ :=
    lemma110_top_circle_embedding continuousΓ periodic continuousφ positive lift
  obtain ⟨H, round⟩ := proved_planar_schoenflies γ embedding
  rw [rangeγ] at round
  have closureΩ : closure (H ⁻¹' ball 0 1) = H ⁻¹' closedBall 0 1 := by
    rw [← H.preimage_closure, closure_ball (0:ℂ) one_ne_zero]
  have frontierΩ : frontier (H ⁻¹' ball 0 1) = range Γ := by
    rw [← H.preimage_frontier, frontier_ball (0:ℂ) one_ne_zero, ← round, H.preimage_image]
  refine ⟨H ⁻¹' ball 0 1, ⟨H, H.image_preimage _, round⟩, isOpen_ball.preimage H.continuous,
    ?_, ?_, frontierΩ, ?_, ?_⟩
  · rw [← H.image_symm]
    exact (isConnected_ball one_pos).image _ H.symm.continuous.continuousOn
  · rw [closureΩ]
    exact H.isCompact_preimage.mpr (isCompact_closedBall 0 1)
  · rw [closure_eq_self_union_frontier, frontierΩ]
  · intro S connected disjoint
    have connectedImage : IsPreconnected (H '' S) := connected.image _ H.continuous.continuousOn
    have sub : H '' S ⊆ ball 0 1 ∪ (closedBall 0 1)ᶜ := by
      rintro _ ⟨z, hz, rfl⟩
      by_cases hb : H z ∈ ball (0:ℂ) 1
      · exact Or.inl hb
      · right
        intro hc
        have hs : H z ∈ sphere (0:ℂ) 1 := by
          rw [← closedBall_sdiff_ball]
          exact ⟨hc, hb⟩
        rw [← round] at hs
        obtain ⟨w, hw, hwz⟩ := hs
        rw [H.injective hwz] at hw
        exact Set.disjoint_left.mp disjoint hz hw
    rcases connectedImage.subset_or_subset isOpen_ball isClosed_closedBall.isOpen_compl
        (disjoint_compl_right_iff_subset.mpr ball_subset_closedBall) sub with h | h
    · left
      intro z hz
      exact h ⟨z, hz, rfl⟩
    · right
      rw [closureΩ, Set.disjoint_left]
      intro z hz hz'
      exact h ⟨z, hz, rfl⟩ hz'

/-- A bounded domain whose boundary curve lies in `D_R` lies in `D_R` (rays to infinity). -/
theorem lemma110_top_domain_subset_ball {Ω C : Set ℂ} (compact : IsCompact (closure Ω))
    (separate : ∀ S : Set ℂ, IsPreconnected S → Disjoint S C → S ⊆ Ω ∨ Disjoint S (closure Ω))
    {R : ℝ} (positive : 0 < R) (inside : C ⊆ ball 0 R) : closure Ω ⊆ ball 0 R := by
  intro z hz
  by_contra hzR
  have hzR' : R ≤ ‖z‖ := by
    rw [mem_ball_zero_iff, not_lt] at hzR
    exact hzR
  have zpos : 0 < ‖z‖ := positive.trans_le hzR'
  obtain ⟨M, hM⟩ := compact.isBounded.subset_closedBall 0
  have Mz : ‖z‖ ≤ M := mem_closedBall_zero_iff.mp (hM hz)
  let S := (fun t : ℝ => t • z) '' Ici 1
  have connected : IsPreconnected S :=
    isPreconnected_Ici.image _ (continuous_id.smul continuous_const).continuousOn
  have disjoint : Disjoint S C := by
    rw [Set.disjoint_left]
    rintro _ ⟨t, ht, rfl⟩ hc
    have small := mem_ball_zero_iff.mp (inside hc)
    have t1 : (1:ℝ) ≤ t := ht
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)] at small
    nlinarith
  rcases separate S connected disjoint with h | h
  · let t := M / ‖z‖ + 1
    have t1 : (1:ℝ) ≤ t := by
      have : 0 ≤ M / ‖z‖ := div_nonneg (zpos.le.trans Mz) zpos.le
      linarith
    have far := mem_closedBall_zero_iff.mp (hM (subset_closure (h ⟨t, t1, rfl⟩)))
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)] at far
    have e : t * ‖z‖ = M + ‖z‖ := by
      simp only [t]
      field_simp
    linarith
  · exact Set.disjoint_left.mp h ⟨1, mem_Ici.mpr le_rfl, one_smul ℝ z⟩ hz

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.lemma110_top_circle_homeomorph
#print axioms TwoAxisHelicoid.lemma110_top_jordan_domain
#print axioms TwoAxisHelicoid.lemma110_top_domain_subset_ball
