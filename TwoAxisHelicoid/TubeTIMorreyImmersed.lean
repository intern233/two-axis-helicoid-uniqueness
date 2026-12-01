import TwoAxisHelicoid.TubeTIDichotomyTame
import TwoAxisHelicoid.TubeFalseBranchTwin
import TwoAxisHelicoid.TubeStableDisk
import TwoAxisHelicoid.ConformalDomainStability
import TwoAxisHelicoid.TubeBranchNormalForm
import TwoAxisHelicoid.HarmonicRegularLocus

/-!
# T_I: the F6 Morrey disk is an immersion on the open disk, given (i) and (ii)

Two named-Prop hypotheses stand for the pieces that are still being written elsewhere.

* `NoTameOssermanArc X`, item **(i)**. No interior point carries an `OssermanArcDatum` together
  with its V-slit data `tube_arc_tame_datum`. This is what the Osserman glue
  `osserman_true_branch_contradiction` will prove for an F6 Morrey disk (workflow osserman-vslit,
  TwoAxisHelicoid/TubeOssermanVSlit*).
* `NoFullyFalseBranch X`, item **(ii)**. No inverse root chart at an interior branch point is
  fully false: `D₁ = h∘ψ − h∘ψ∘(ω·)` does not vanish on a punctured neighbourhood of `0`. Its chart
  hypotheses and its conclusion are exactly those of `tube_twin_not_fully_false`
  (TwoAxisHelicoid/TubeFalseBranchTwin.lean), so `noFullyFalseBranch_of_twin` derives (ii) from the twin-degree
  argument once interior avoidance (TwoAxisHelicoid/TubeInteriorAvoidance*) and the boundary trace are supplied.

Results:
* `harmonic_conformal_disk_unbranched`, the abstract T_I. A nonconstant weakly conformal harmonic
  map of the unit disk with (i) and (ii) has injective derivative at every interior point. At a
  branch point `osserman_branch_dichotomy_tame` (TwoAxisHelicoid/TubeTIDichotomyTame.lean) gives (F) or (O);
  (ii) excludes (F) and (i) excludes (O).
* `IsTubeRegionBarrier.morrey_regular_locus_eq_ball`: for an F6 Morrey disk (the output data of
  `IsTubeRegionBarrier.stable_disk`) with (i) and (ii) for its coordinates,
  `barrierRegularLocus Q = ball 0 1`.
* `IsTubeRegionBarrier.OssermanGlue h γU` and `IsTubeRegionBarrier.FalseBranchExclusion h γU`:
  (i) and (ii) for every F6 Morrey disk of the barrier `h` spanning `γU`.
  `IsTubeRegionBarrier.stable_disk_immersed` is `IsTubeRegionBarrier.stable_disk` with, in
  addition, `barrierRegularLocus Q = ball 0 1`.

The dichotomy comes from the clash-free `TwoAxisHelicoid.TI` chain. The original chain
(TwoAxisHelicoid/TubeBranchPolarJet.lean onwards) declares `TwoAxisHelicoid.radialPartial`, which clashes with
TwoAxisHelicoid/PolarLengthCalculus.lean, a dependency of this module through TwoAxisHelicoid/TubeStableDisk.lean.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Function MeasureTheory Topology InnerProductSpace Metric
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Topology
open scoped Topology Manifold RealInnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-! ### The two hypotheses, for a coordinate map -/

/-- **(i)** No interior point of the unit disk carries an Osserman arc datum together with its
V-slit data. -/
def NoTameOssermanArc (X : ℂ → Fin 3 → ℝ) : Prop :=
  ∀ z₀ ∈ ball (0:ℂ) 1, ∀ (t₁ : ℝ) (γ γ' : ℝ → ℂ) (τ₁ τ₂ ζ ψ : ℂ → ℂ) (θ : ℝ → ℝ) (w : ℂ)
    (ρ R : ℝ), OssermanArcDatum X z₀ t₁ γ γ' τ₁ τ₂ →
      tube_arc_tame_datum z₀ t₁ γ γ' τ₁ τ₂ ζ ψ θ w ρ R → False

/-- **(ii)** No inverse root chart at an interior branch point is fully false. Same chart
hypotheses and conclusion as `tube_twin_not_fully_false`. -/
def NoFullyFalseBranch (X : ℂ → Fin 3 → ℝ) : Prop :=
  ∀ z₀ ∈ ball (0:ℂ) 1, ∀ (m : ℕ), 1 ≤ m → ∀ (p : Fin 3 → ℂ), p ≠ 0 → ComplexNull p →
    ∀ (r : ℝ) (ψ : ℂ → ℂ) (Lψ : ℂ → ℂ →L[ℝ] ℂ), 0 < r → ψ 0 = z₀ →
      ContinuousOn ψ (closedBall 0 r) → InjOn ψ (closedBall 0 r) →
      (∀ l ∈ ball (0:ℂ) r, l ≠ 0 → HasFDerivAt ψ (Lψ l) l ∧ ∀ w, ‖Lψ l w - w‖ ≤ ‖w‖ / 2) →
      (∀ l ∈ closedBall (0:ℂ) r,
        ((m:ℝ)+1) • nullFrameProjection p (X (ψ l) - X z₀) = l ^ (m+1)) →
      ¬ ∀ᶠ l in 𝓝[≠] (0:ℂ), branchHeight X z₀ (nullFrameNormal p) (ψ l) =
          branchHeight X z₀ (nullFrameNormal p) (ψ (exp (2 * Real.pi * I / ((m + 1 : ℕ) : ℂ)) * l))

/-- **(ii) from the twin-degree argument.** The hypotheses of `tube_twin_not_fully_false`:
continuity, harmonicity and conformality on the disk, an embedded `C¹` boundary loop `γ` with trace
`X ∘ e^{iθ} = γ ∘ σ`, `deg σ = ±1`, and interior avoidance `X(D) ∩ γ = ∅`. -/
theorem noFullyFalseBranch_of_twin {X : ℂ → Fin 3 → ℝ} {γ : OrientationCircle → Fin 3 → ℝ}
    {σ : OrientationCircle → OrientationCircle} {d : ℤ}
    (cont : ContinuousOn X (closedBall 0 1))
    (harm : ∀ z ∈ ball (0:ℂ) 1, ∀ j, HarmonicAt (fun w => X w j) z)
    (conf : ∀ z ∈ ball (0:ℂ) 1, ConformalCoordinateDerivatives X z)
    (γcont : Continuous γ) (γinj : Function.Injective γ) {γ' : ℝ → Fin 3 → ℝ}
    (γderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ => γ s) (γ' t) t) (γimm : ∀ t : ℝ, γ' t ≠ 0)
    (σdeg : HasOrientationCircleDegree σ d) (hd : d = 1 ∨ d = -1)
    (trace : ∀ a, X (orientationRay a) = γ (σ a))
    (avoid : ∀ z ∈ ball (0:ℂ) 1, ∀ a, X z ≠ γ a) : NoFullyFalseBranch X :=
  fun _ hz₀ _ hm _ p0 nullp _ _ _ r0 ψ0 ψcont ψinj ψderiv ψproj =>
    tube_twin_not_fully_false cont harm conf γcont γinj γderiv γimm σdeg hd trace avoid hz₀ hm p0
      nullp r0 ψ0 ψcont ψinj ψderiv ψproj

/-! ### The abstract T_I -/

/-- **T_I, abstract form.** A nonconstant weakly conformal harmonic map of the unit disk with
(i) and (ii) has no interior branch points. -/
theorem harmonic_conformal_disk_unbranched {X : ℂ → Fin 3 → ℝ}
    (harmonic : ∀ z ∈ ball (0:ℂ) 1, ∀ j, HarmonicAt (fun w => X w j) z)
    (conformal : ∀ z ∈ ball (0:ℂ) 1, ConformalCoordinateDerivatives X z)
    (nonconstant : ∃ x ∈ ball (0:ℂ) 1, ∃ y ∈ ball (0:ℂ) 1, X x ≠ X y)
    (glue : NoTameOssermanArc X) (noFalse : NoFullyFalseBranch X) :
    ∀ z ∈ ball (0:ℂ) 1, Function.Injective (fderiv ℝ X z) := by
  intro z₀ hz₀
  have near : ball (0:ℂ) 1 ∈ 𝓝 z₀ := isOpen_ball.mem_nhds hz₀
  have harmonicEv : ∀ᶠ z in 𝓝 z₀, ∀ j, HarmonicAt (fun w => X w j) z :=
    Filter.mem_of_superset near fun z hz => harmonic z hz
  have conformalEv : ∀ᶠ z in 𝓝 z₀, ConformalCoordinateDerivatives X z :=
    Filter.mem_of_superset near fun z hz => conformal z hz
  have dX : DifferentiableAt ℝ X z₀ :=
    (analyticAt_pi_iff.mpr fun j =>
      _root_.HarmonicAt.analyticAt (harmonic z₀ hz₀ j)).differentiableAt
  rw [harmonic_conformal_regular_iff_coefficient_ne_zero dX (conformal z₀ hz₀)]
  obtain ⟨m, Ψ, anΨ, Ψ0, nullΨ, fac, -⟩ := harmonic_conformal_branch_normal_form_of_nonconstant
    isOpen_ball (convex_ball (0:ℂ) 1).isPreconnected harmonic conformal nonconstant hz₀
  rcases Nat.eq_zero_or_pos m with hm | hm
  · rw [fac.self_of_nhds, hm, pow_zero, one_smul]
    exact Ψ0
  · exfalso
    have hm1 : 1 ≤ m := hm
    obtain ⟨r, ψ, Lψ, _, rpos, -, ψ0, ψcont, ψinj, -, ψderiv, projection, -, -, -, -, alt⟩ :=
      osserman_branch_dichotomy_tame harmonicEv conformalEv hm1 anΨ Ψ0 nullΨ fac
    rcases alt with fullyFalse | ⟨t₁, _, datum, tame⟩
    · apply noFalse z₀ hz₀ m hm1 (Ψ z₀) Ψ0 nullΨ r ψ Lψ rpos ψ0 ψcont ψinj ψderiv projection
      have hb : ball (0:ℂ) r ∈ 𝓝 (0:ℂ) := isOpen_ball.mem_nhds (mem_ball_self rpos)
      filter_upwards [nhdsWithin_le_nhds hb] with l hl
      have hX := fullyFalse l hl
      simp only [branchHeight, hX]
    · exact glue z₀ hz₀ t₁ _ _ _ _ _ _ _ _ _ _ datum tame

/-! ### The F6 Morrey disk -/

variable {S Ω : Set 𝔼} {x₀ : 𝔼} {R c : ℝ} {δ : 𝔼 → ℝ}

/-- **T_I for an F6 Morrey disk.** A Morrey disk of the conformal domain metric of a region
barrier, with a smooth extension, harmonic inside and spanning a nonconstant loop (the output data
of `IsTubeRegionBarrier.stable_disk`), is an immersion on the whole open disk once (i) and (ii)
hold for its coordinates. -/
theorem IsTubeRegionBarrier.morrey_regular_locus_eq_ball (h : IsTubeRegionBarrier S Ω x₀ R c δ)
    {γU : freeLoop h.positive} (nonconstant : ∃ a b, γU a ≠ γU b)
    {q : C(closedDisk, h.positive)} {Q : ℂ → h.positive}
    (hq : IsMorreyDisk (canonicalPositiveDomainMetric (euclideanMetric (E := 𝔼)) h.smooth
      h.positive h.mem_positive) γU q)
    (hQ : SmoothDiskExtension (E := 𝔼) q Q)
    (harmonic : ∀ z ∈ ball (0:ℂ) 1, HarmonicAt (fun w => (Q w : 𝔼)) z)
    (glue : NoTameOssermanArc (surfaceCartesianEquiv ∘ fun w => (Q w : 𝔼)))
    (noFalse : NoFullyFalseBranch (surfaceCartesianEquiv ∘ fun w => (Q w : 𝔼))) :
    (barrierRegularLocus Q : Set ℂ) = ball (0:ℂ) 1 := by
  have data : ∀ z ∈ ball (0:ℂ) 1,
      (∀ j, HarmonicAt (fun w => (surfaceCartesianEquiv ∘ fun w => (Q w : 𝔼)) w j) z) ∧
        ConformalCoordinateDerivatives (surfaceCartesianEquiv ∘ fun w => (Q w : 𝔼)) z :=
    fun z hz => euclidean_coordinate_data_of_harmonic_conformal (harmonic z hz)
      (canonical_domain_morrey_bridge h.smooth h.positive h.mem_positive hq hQ hz).2.1
  have nonconst := canonical_domain_morrey_coordinates_nonconstant h.smooth h.positive
    h.mem_positive hq hQ nonconstant
  have regular := harmonic_conformal_disk_unbranched (fun z hz => (data z hz).1)
    (fun z hz => (data z hz).2) nonconst glue noFalse
  have eq : {z ∈ ball (0:ℂ) 1 | Function.Injective
      (fderiv ℝ (surfaceCartesianEquiv ∘ fun w => (Q w : 𝔼)) z)} = ball (0:ℂ) 1 :=
    Set.ext fun z => ⟨fun hz => hz.1, fun hz => ⟨hz, regular z hz⟩⟩
  show interior {z ∈ ball (0:ℂ) 1 | Function.Injective
    (fderiv ℝ (surfaceCartesianEquiv ∘ fun w => (Q w : 𝔼)) z)} = ball (0:ℂ) 1
  rw [eq, isOpen_ball.interior_eq]

/-- **(i) for the barrier**: every F6 Morrey disk of `h` spanning `γU` satisfies (i). -/
def IsTubeRegionBarrier.OssermanGlue (h : IsTubeRegionBarrier S Ω x₀ R c δ)
    (γU : freeLoop h.positive) : Prop :=
  ∀ (q : C(closedDisk, h.positive)) (Q : ℂ → h.positive),
    IsMorreyDisk (canonicalPositiveDomainMetric (euclideanMetric (E := 𝔼)) h.smooth h.positive
      h.mem_positive) γU q →
    SmoothDiskExtension (E := 𝔼) q Q →
    (∀ z ∈ closedBall (0:ℂ) 1, δ (Q z) = 1) →
    (∀ z ∈ ball (0:ℂ) 1, HarmonicAt (fun w => (Q w : 𝔼)) z) →
    NoTameOssermanArc (surfaceCartesianEquiv ∘ fun w => (Q w : 𝔼))

/-- **(ii) for the barrier**: every F6 Morrey disk of `h` spanning `γU` satisfies (ii). -/
def IsTubeRegionBarrier.FalseBranchExclusion (h : IsTubeRegionBarrier S Ω x₀ R c δ)
    (γU : freeLoop h.positive) : Prop :=
  ∀ (q : C(closedDisk, h.positive)) (Q : ℂ → h.positive),
    IsMorreyDisk (canonicalPositiveDomainMetric (euclideanMetric (E := 𝔼)) h.smooth h.positive
      h.mem_positive) γU q →
    SmoothDiskExtension (E := 𝔼) q Q →
    (∀ z ∈ closedBall (0:ℂ) 1, δ (Q z) = 1) →
    (∀ z ∈ ball (0:ℂ) 1, HarmonicAt (fun w => (Q w : 𝔼)) z) →
    NoFullyFalseBranch (surfaceCartesianEquiv ∘ fun w => (Q w : 𝔼))

/-- **T_I for the stable disk.** `IsTubeRegionBarrier.stable_disk`, with in addition
`barrierRegularLocus Q = ball 0 1`, given (i) and (ii) for the barrier. -/
theorem IsTubeRegionBarrier.stable_disk_immersed (h : IsTubeRegionBarrier S Ω x₀ R c δ)
    (γU : freeLoop h.positive) (hγ : IsSmoothEmbeddedLoop (E := 𝔼) γU)
    (onCore : ∀ θ, δ (γU θ) = 1) {v : C(closedDisk, h.positive)} {V : ℂ → h.positive}
    (extension : SmoothDiskExtension (E := 𝔼) v V) (trace : diskTrace v = γU)
    (glue : h.OssermanGlue γU) (noFalse : h.FalseBranchExclusion γU) :
    ∃ (q : C(closedDisk, h.positive)) (Q : ℂ → h.positive),
      IsMorreyDisk (canonicalPositiveDomainMetric (euclideanMetric (E := 𝔼)) h.smooth h.positive
        h.mem_positive) γU q ∧
      ∃ _ : SmoothDiskExtension (E := 𝔼) q Q,
        (∀ z ∈ closedBall (0:ℂ) 1, δ (Q z) = 1) ∧
        (∀ z ∈ ball (0:ℂ) 1, HarmonicAt (fun w => (Q w : 𝔼)) z) ∧
        (∀ z ∈ closedBall (0:ℂ) 1, (Q z : 𝔼) ∈ Ω ∩ ball x₀ R) ∧
        (barrierRegularLocus Q : Set ℂ) = ball (0:ℂ) 1 := by
  obtain ⟨q, Q, hq, hQ, core, harmonic, inside⟩ := h.stable_disk γU hγ onCore extension trace
  exact ⟨q, Q, hq, hQ, core, harmonic, inside,
    h.morrey_regular_locus_eq_ball (smooth_embedded_open_loop_nonconstant hγ) hq hQ harmonic
      (glue q Q hq hQ core harmonic) (noFalse q Q hq hQ core harmonic)⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.noFullyFalseBranch_of_twin
#print axioms TwoAxisHelicoid.harmonic_conformal_disk_unbranched
#print axioms TwoAxisHelicoid.IsTubeRegionBarrier.morrey_regular_locus_eq_ball
#print axioms TwoAxisHelicoid.IsTubeRegionBarrier.stable_disk_immersed
