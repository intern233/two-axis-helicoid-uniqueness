import TwoAxisHelicoid.LemmaOneTenTopologyLevel
import TwoAxisHelicoid.LemmaOneTenTopologyDomain
import TwoAxisHelicoid.LemmaOneTenTopologyMaximum

/-!
# CM II Lemma 1.10, topology T1–T5: the level circle bounds a disk inside the cylinder

CM II, proof of Lemma 1.10 (`external-search/colding-minicozzi-multivalued-graphs.txt`, p. 4):
"`Π⁻¹(∂D_{2s}) ∩ B_{8s}` consists of disjoint embedded circles which are graphs over `∂D_{2s}`
… Since `x₁² + x₂²` is subharmonic on the disk `B_{8s}`, these circles bound disks in `B_{8s}`
which are then graphs by Radó's theorem."

`GaussPolarImmersion.lemma110_top_level_disk` proves, under the hypotheses of
`PlanarLemmaOneTenCore`, everything before the Radó step, for the level circle `Γ₀` through the
first crossing of the positive real axis (`f = lemma110TopProjection unit F = Π_e (F - F 0)` in
isometric coordinates of `e⊥`):

* `Γ₀ = range Γ`, with `Γ` smooth and `2π`-periodic and `f (Γ t) = 2s e^{it}`; `Γ₀` lies in the
  annulus `2s ≤ |z| < 7s`; `f` maps `Γ₀` homeomorphically onto the circle `∂D_{2s}`. Since `F` is
  injective, `F(Γ₀)` is an embedded closed curve projecting homeomorphically onto `∂D_{2s}`.
* `Ω` is a Jordan domain (`H(Ω) = D`, `H(Γ₀) = S¹` for a homeomorphism `H` of the plane) with
  `∂Ω = Γ₀`, `closure Ω = Ω ∪ Γ₀ ⊆ D_{7s}`, and `D_{2s} ⊆ Ω` (so `D_s ⊆ Ω`).
* `F(closure Ω)` lies in the solid cylinder over `D̄_{2s}`, and `F(Ω)` in the open one (no holes:
  `‖Π(F - F 0)‖ < 2s` on all of `Ω`). This is the convex hull property in the non-conformal Gauss
  parameter (`lemma110_top_cylinder_hull`).
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Complex Filter Metric Topology
open scoped ContDiff Topology RealInnerProductSpace

namespace GaussPolarImmersion
variable {F : ℂ → Fin 3 → ℝ} {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ} {κ : ℂ → ℝ} {s : ℝ}
  {e : SurfaceEuclideanSpace}

/-- **CM II Lemma 1.10, topological part (T1–T5).** Under the hypotheses of
`PlanarLemmaOneTenCore`, the level circle `Γ₀ = range Γ` of `‖Π(F - F 0)‖ = 2s` through the
first crossing of the positive real axis bounds a Jordan domain `Ω ⊇ D_{2s}` whose image lies in
the cylinder over `D_{2s}`, and `F(Γ₀)` projects homeomorphically onto `∂D_{2s}`. -/
theorem lemma110_top_level_disk (h : GaussPolarImmersion F b κ (9*s)) (hs : 0 < s)
    (unit : ‖e‖ = 1) (injective : InjOn F (ball (0:ℂ) (9*s)))
    (flat : ∀ z : ℂ, 2*s ≤ ‖z‖ → ‖z‖ ≤ 8*s → ‖euclideanUnitChartNormal F z - e‖ ≤ 1/10)
    (far : ∀ z : ℂ, 7*s ≤ ‖z‖ → ‖z‖ < 8*s →
      2*s < ‖fixedNormalProjection e (coordinateToEuclidean (F z) - coordinateToEuclidean (F 0))‖)
    (near : ∀ z ∈ ball (0:ℂ) (9*s),
      ‖fixedNormalProjection e (coordinateToEuclidean (F z) - coordinateToEuclidean (F 0))‖ ≤ ‖z‖) :
    ∃ (Ω : Set ℂ) (Γ : ℝ → ℂ),
      -- the boundary curve `Γ₀ = range Γ`
      ContDiff ℝ ∞ Γ ∧ Periodic Γ (2 * Real.pi) ∧
      (∀ t, lemma110TopProjection unit F (Γ t) = circleMap 0 (2*s) t) ∧
      (∀ z ∈ range Γ, 2*s ≤ ‖z‖ ∧ ‖z‖ < 7*s) ∧
      (∃ P : range Γ ≃ₜ sphere (0:ℂ) (2*s), ∀ z, (P z : ℂ) = lemma110TopProjection unit F z) ∧
      -- the Jordan domain `Ω`
      (∃ H : ℂ ≃ₜ ℂ, H '' Ω = ball 0 1 ∧ H '' range Γ = sphere 0 1) ∧
      IsOpen Ω ∧ IsConnected Ω ∧ IsCompact (closure Ω) ∧ frontier Ω = range Γ ∧
      closure Ω = Ω ∪ range Γ ∧ closure Ω ⊆ ball 0 (7*s) ∧ ball 0 (2*s) ⊆ Ω ∧
      -- `F(Ω)` lies in the cylinder over `D_{2s}`
      (∀ z ∈ closure Ω, ‖fixedNormalProjection e
        (coordinateToEuclidean (F z) - coordinateToEuclidean (F 0))‖ ≤ 2*s) ∧
      (∀ z ∈ Ω, ‖fixedNormalProjection e
        (coordinateToEuclidean (F z) - coordinateToEuclidean (F 0))‖ < 2*s) := by
  obtain ⟨Γ, t₀, smooth, periodic, inL, liftΓ, pos, -, z₀Γ, below⟩ :=
    h.lemma110_top_level_curve hs unit injective flat far near
  have bounds : ∀ z ∈ range Γ, 2*s ≤ ‖z‖ ∧ ‖z‖ < 7*s := by
    rintro _ ⟨t, rfl⟩
    exact lemma110_top_level_bounds hs unit far near (inL t)
  have continuousΓ := smooth.continuous
  have two : 0 < 2*s := by linarith
  have subBall9 : range Γ ⊆ ball (0:ℂ) (9*s) := fun z hz =>
    mem_ball_zero_iff.mpr (by linarith [(bounds z hz).2])
  have continuousφ : ContinuousOn (lemma110TopProjection unit F) (range Γ) :=
    (h.lemma110_top_projection_continuousOn unit).mono subBall9
  obtain ⟨P, hP⟩ := lemma110_top_circle_homeomorph continuousΓ periodic continuousφ two liftΓ
  obtain ⟨Ω, Hdata, openΩ, connectedΩ, compactΩ, frontierΩ, closureΩ, separate⟩ :=
    lemma110_top_jordan_domain continuousΓ periodic continuousφ two liftΓ
  have sub7 : closure Ω ⊆ ball 0 (7*s) := lemma110_top_domain_subset_ball compactΩ separate
    (by linarith) (fun z hz => mem_ball_zero_iff.mpr (bounds z hz).2)
  have sub9 : closure Ω ⊆ ball (0:ℂ) (9*s) := sub7.trans (ball_subset_ball (by linarith))
  -- on the boundary curve the projection has norm `2s`
  have onΓ : ∀ z ∈ range Γ, ‖fixedNormalProjection e
      (coordinateToEuclidean (F z) - coordinateToEuclidean (F 0))‖ = 2*s := by
    rintro _ ⟨t, rfl⟩
    rw [← lemma110_top_projection_norm unit, liftΓ, norm_circleMap_zero, abs_of_pos two]
  -- the convex hull property
  have cylinder := lemma110_top_cylinder_hull isOpen_ball
    (fun z hz => (h.smooth z hz).of_le (by norm_num)) h.immersion h.minimal compactΩ sub9 unit
    two.le (fun z hz => (onΓ z (by rw [← frontierΩ]; exact frontier_closure_subset hz)).le)
  have cylinderφ : ∀ z ∈ closure Ω, ‖lemma110TopProjection unit F z‖ ≤ 2*s := fun z hz => by
    rw [lemma110_top_projection_norm]
    exact cylinder z hz
  -- no point of `Ω` lies on the cylinder
  have strict : ∀ z ∈ Ω, ‖lemma110TopProjection unit F z‖ < 2*s := by
    intro z hz
    refine lt_of_le_of_ne (cylinderφ z (subset_closure hz)) (fun heq => ?_)
    have hz7 := mem_ball_zero_iff.mp (sub7 (subset_closure hz))
    have hz2 : 2*s ≤ ‖z‖ := by
      rw [← heq, lemma110_top_projection_norm]
      exact near z (sub9 (subset_closure hz))
    obtain ⟨ψ, hzψ, hψ, -, -⟩ := h.lemma110_top_level_chart hs unit flat hz2 hz7
    have nhd : ψ '' (Ω ∩ ψ.source) ∈ 𝓝 (ψ z) :=
      ψ.image_mem_nhds hzψ (Filter.inter_mem (openΩ.mem_nhds hz) (ψ.open_source.mem_nhds hzψ))
    obtain ⟨ε, εpos, hε⟩ := Metric.mem_nhds_iff.mp nhd
    obtain ⟨w, hw⟩ : ∃ w : ℂ, w = (1 + ε / (4*s)) • lemma110TopProjection unit F z := ⟨_, rfl⟩
    have hψz : ψ z = lemma110TopProjection unit F z := by rw [hψ]
    have distW : dist w (ψ z) < ε := by
      rw [hψz, dist_eq_norm, hw]
      have e₁ : (1 + ε / (4*s)) • lemma110TopProjection unit F z - lemma110TopProjection unit F z =
          (ε / (4*s)) • lemma110TopProjection unit F z := by
        rw [add_smul, one_smul]
        abel
      rw [e₁, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), heq]
      have e₂ : ε / (4*s) * (2*s) = ε / 2 := by
        field_simp
        ring
      rw [e₂]
      linarith
    obtain ⟨y, ⟨hyΩ, -⟩, hyw⟩ := hε distW
    have hy : lemma110TopProjection unit F y = w := by
      rw [← hyw, hψ]
    have normW : ‖w‖ = (1 + ε / (4*s)) * (2*s) := by
      rw [hw, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), heq]
    have small := cylinderφ y (subset_closure hyΩ)
    rw [hy, normW] at small
    have gain : 0 < ε / (4*s) * (2*s) := by positivity
    nlinarith
  -- the origin lies in `Ω`: follow the positive real axis up to the first crossing
  have zeroΩ : (0:ℂ) ∈ Ω := by
    obtain ⟨ψ, hz₀, hψ, -, -⟩ := h.lemma110_top_level_chart hs unit flat (bounds _ z₀Γ).1
      (bounds _ z₀Γ).2
    have target : ψ (t₀ : ℂ) ∈ ψ.target := ψ.map_source hz₀
    obtain ⟨ρ, ρpos, hρ⟩ := Metric.isOpen_iff.mp ψ.open_target _ target
    have levelA : ∀ w ∈ ball (ψ (t₀ : ℂ)) ρ, lemma110TopProjection unit F (ψ.symm w) = w := by
      intro w hw
      rw [← hψ]
      exact ψ.right_inv (hρ hw)
    have connectedA : IsPreconnected (ψ.symm '' (ball (ψ (t₀ : ℂ)) ρ ∩ ball 0 (2*s))) :=
      ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected.image _
        (ψ.continuousOn_symm.mono (fun w hw => hρ hw.1))
    have disjointA : Disjoint (ψ.symm '' (ball (ψ (t₀ : ℂ)) ρ ∩ ball 0 (2*s))) (range Γ) := by
      rw [Set.disjoint_left]
      rintro _ ⟨w, ⟨hwB, hw2⟩, rfl⟩ hΓ'
      have h₁ := onΓ _ hΓ'
      rw [← lemma110_top_projection_norm unit, levelA w hwB] at h₁
      have h₂ := mem_ball_zero_iff.mp hw2
      linarith
    have nbhd : ψ.symm '' ball (ψ (t₀ : ℂ)) ρ ∈ 𝓝 (t₀ : ℂ) := by
      have h₁ := ψ.symm.image_mem_nhds (x := ψ (t₀ : ℂ)) target (ball_mem_nhds _ ρpos)
      rwa [ψ.left_inv hz₀] at h₁
    have meetΩ : ∃ y ∈ ψ.symm '' (ball (ψ (t₀ : ℂ)) ρ ∩ ball 0 (2*s)), y ∈ Ω := by
      have closure₀ : (t₀ : ℂ) ∈ closure Ω := by
        rw [closureΩ]
        exact Or.inr z₀Γ
      obtain ⟨y, hyN, hyΩ⟩ := mem_closure_iff_nhds.mp closure₀ _ nbhd
      obtain ⟨w, hwB, rfl⟩ := hyN
      refine ⟨ψ.symm w, ⟨w, ⟨hwB, ?_⟩, rfl⟩, hyΩ⟩
      have h₁ := strict _ hyΩ
      rw [levelA w hwB] at h₁
      exact mem_ball_zero_iff.mpr h₁
    have AΩ : ψ.symm '' (ball (ψ (t₀ : ℂ)) ρ ∩ ball 0 (2*s)) ⊆ Ω := by
      rcases separate _ connectedA disjointA with h₁ | h₁
      · exact h₁
      · obtain ⟨y, hyA, hyΩ⟩ := meetΩ
        exact absurd (subset_closure hyΩ) (Set.disjoint_left.mp h₁ hyA)
    obtain ⟨t, htI, htB⟩ : ∃ t ∈ Ico (0:ℝ) t₀, (t : ℂ) ∈ ψ.symm '' ball (ψ (t₀ : ℂ)) ρ := by
      have h₁ : ∀ᶠ τ : ℝ in 𝓝[<] t₀, (τ : ℂ) ∈ ψ.symm '' ball (ψ (t₀ : ℂ)) ρ :=
        nhdsWithin_le_nhds (Complex.continuous_ofReal.continuousAt.preimage_mem_nhds nbhd)
      have h₂ : ∀ᶠ τ : ℝ in 𝓝[<] t₀, τ ∈ Ico (0:ℝ) t₀ := Ico_mem_nhdsLT pos
      obtain ⟨τ, hτ₁, hτ₂⟩ := (h₂.and h₁).exists
      exact ⟨τ, hτ₁, hτ₂⟩
    have tΩ : (t : ℂ) ∈ Ω := by
      apply AΩ
      obtain ⟨w, hwB, hwt⟩ := htB
      refine ⟨w, ⟨hwB, ?_⟩, hwt⟩
      have h₁ := below t htI
      rw [← hwt, levelA w hwB] at h₁
      exact mem_ball_zero_iff.mpr h₁
    have connectedSeg : IsPreconnected ((fun τ : ℝ => (τ : ℂ)) '' Icc 0 t) :=
      isPreconnected_Icc.image _ Complex.continuous_ofReal.continuousOn
    have disjointSeg : Disjoint ((fun τ : ℝ => (τ : ℂ)) '' Icc 0 t) (range Γ) := by
      rw [Set.disjoint_left]
      rintro _ ⟨τ, hτ, rfl⟩ hΓ'
      have h₁ := below τ ⟨hτ.1, hτ.2.trans_lt htI.2⟩
      rw [lemma110_top_projection_norm, onΓ _ hΓ'] at h₁
      exact lt_irrefl _ h₁
    rcases separate _ connectedSeg disjointSeg with h₁ | h₁
    · exact h₁ ⟨0, ⟨le_rfl, htI.1⟩, Complex.ofReal_zero⟩
    · exact absurd (subset_closure tΩ) (Set.disjoint_left.mp h₁ ⟨t, ⟨htI.1, le_rfl⟩, rfl⟩)
  -- hence the whole disk `D_{2s}` lies in `Ω`
  have ballΩ : ball (0:ℂ) (2*s) ⊆ Ω := by
    have disjointBall : Disjoint (ball (0:ℂ) (2*s)) (range Γ) := by
      rw [Set.disjoint_left]
      intro z hz hzΓ
      have h₁ := (bounds z hzΓ).1
      have h₂ := mem_ball_zero_iff.mp hz
      linarith
    rcases separate _ (convex_ball _ _).isPreconnected disjointBall with h₁ | h₁
    · exact h₁
    · exact absurd (subset_closure zeroΩ) (Set.disjoint_left.mp h₁ (mem_ball_self two))
  refine ⟨Ω, Γ, smooth, periodic, liftΓ, bounds, ⟨P, hP⟩, Hdata, openΩ, connectedΩ, compactΩ,
    frontierΩ, closureΩ, sub7, ballΩ, cylinder, fun z hz => ?_⟩
  rw [← lemma110_top_projection_norm unit]
  exact strict z hz

end GaussPolarImmersion

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.GaussPolarImmersion.lemma110_top_level_disk
