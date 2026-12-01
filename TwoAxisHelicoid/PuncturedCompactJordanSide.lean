import TwoAxisHelicoid.ProvedPlanarSchoenflies

/-!
A Jordan curve in one plane chart of a punctured compact surface has a
nonempty compact side in the punctured surface.

If the bounded chart disk avoids the puncture, that disk is the compact
side. If the puncture lies inside it, the complement of its open interior
in the entire compact surface is the compact side. The latter may carry
the full genus; no planarity of that side is assumed.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Metric Topology Filter
open scoped Topology

theorem compact_lift_away_from_point {N : Type*} [TopologicalSpace N]
    {o : N} {C : Set N} (compact : IsCompact C) (away : o ∉ C) :
    IsCompact ((Subtype.val : {x : N // x ≠ o} → N) ⁻¹' C) := by
  have contains : C ⊆ range (Subtype.val : {x : N // x ≠ o} → N) := by
    intro x hx
    exact ⟨⟨x, fun equal => away (equal ▸ hx)⟩, rfl⟩
  apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
  rwa [image_preimage_eq_of_subset contains]

/-- A round circle in an open plane chart has a compact side after
one point of the compact surface is removed. Both possible locations of
the puncture are handled explicitly. -/
theorem punctured_compact_round_chart_side {N : Type*} [TopologicalSpace N]
    [T2Space N] [CompactSpace N] (o : N) (k : ℂ → N) (embedding : IsOpenEmbedding k)
    (away : ∀ z : sphere (0 : ℂ) 1, k z ≠ o) :
    ∃ K : Set {x : N // x ≠ o}, IsCompact K ∧ (interior K).Nonempty ∧
      ∀ p ∈ K, p ∉ interior K → ∃ z : sphere (0 : ℂ) 1, k z = p.1 := by
  let D := k '' closedBall (0 : ℂ) 1
  let O := k '' ball (0 : ℂ) 1
  have compactD : IsCompact D := (isCompact_closedBall _ _).image embedding.continuous
  have openO : IsOpen O := embedding.isOpenMap _ isOpen_ball
  have subset : O ⊆ D := image_mono ball_subset_closedBall
  have boundary (x : N) (inD : x ∈ D) (notO : x ∉ O) :
      ∃ z : sphere (0 : ℂ) 1, k z = x := by
    obtain ⟨z, hz, rfl⟩ := inD
    have notBall : z ∉ ball (0 : ℂ) 1 := fun member => notO ⟨z, member, rfl⟩
    refine ⟨⟨z, ?_⟩, rfl⟩
    rw [mem_sphere_zero_iff_norm]
    exact le_antisymm (mem_closedBall_zero_iff.mp hz)
      (le_of_not_gt fun less => notBall (mem_ball_zero_iff.mpr less))
  by_cases pointD : o ∈ D
  · have pointO : o ∈ O := by
      by_contra outside
      obtain ⟨z, same⟩ := boundary o pointD outside
      exact away z same
    let K : Set {x : N // x ≠ o} := Subtype.val ⁻¹' Oᶜ
    have compactK : IsCompact K :=
      compact_lift_away_from_point openO.isClosed_compl.isCompact (not_not.mpr pointO)
    have inside {p : {x : N // x ≠ o}} (outside : p.1 ∉ D) : p ∈ interior K := by
      apply mem_interior_iff_mem_nhds.mpr
      have neighborhood := (compactD.isClosed.isOpen_compl.preimage continuous_subtype_val).mem_nhds outside
      exact mem_of_superset neighborhood (fun q hq => fun h => hq (subset h))
    have farD : k (2 : ℂ) ∉ D := by
      rintro ⟨z, hz, same⟩
      have equal : z = 2 := embedding.injective same
      rw [equal] at hz
      norm_num at hz
    have farPoint : k (2 : ℂ) ≠ o := fun equal => farD (equal ▸ pointD)
    refine ⟨K, compactK, ⟨⟨k 2, farPoint⟩, inside farD⟩, ?_⟩
    intro p hp noninterior
    have inD : p.1 ∈ D := by_contra fun outside => noninterior (inside outside)
    exact boundary p.1 inD hp
  · let K : Set {x : N // x ≠ o} := Subtype.val ⁻¹' D
    have compactK : IsCompact K := compact_lift_away_from_point compactD pointD
    have inside {p : {x : N // x ≠ o}} (inO : p.1 ∈ O) : p ∈ interior K := by
      apply mem_interior_iff_mem_nhds.mpr
      have neighborhood := (openO.preimage continuous_subtype_val).mem_nhds inO
      exact mem_of_superset neighborhood (fun _ hq => subset hq)
    have centerO : k 0 ∈ O := ⟨0, mem_ball_self (by norm_num), rfl⟩
    have centerPoint : k 0 ≠ o := fun equal => pointD (equal ▸ subset centerO)
    refine ⟨K, compactK, ⟨⟨k 0, centerPoint⟩, inside centerO⟩, ?_⟩
    intro p hp noninterior
    exact boundary p.1 hp (fun inO => noninterior (inside inO))

/-- Every Jordan curve lying in one actual plane chart and avoiding the
puncture bounds some compact surface region with nonempty interior.
The boundary of that region is contained in the given actual curve. -/
theorem punctured_compact_jordan_chart_side {N : Type*} [TopologicalSpace N]
    [T2Space N] [CompactSpace N] (o : N) (j : ℂ → N) (chart : IsOpenEmbedding j)
    (γ : sphere (0 : ℂ) 1 → ℂ) (embedding : IsEmbedding γ)
    (away : ∀ z, j (γ z) ≠ o) :
    ∃ K : Set {x : N // x ≠ o}, IsCompact K ∧ (interior K).Nonempty ∧
      ∀ p ∈ K, p ∉ interior K → ∃ z : sphere (0 : ℂ) 1, j (γ z) = p.1 := by
  obtain ⟨T, sphere⟩ := proved_planar_schoenflies γ embedding
  let k := j ∘ T.symm
  have source (z : Metric.sphere (0 : ℂ) 1) : ∃ w, T.symm z = γ w := by
    have member : z.1 ∈ T '' range γ := sphere.symm ▸ z.2
    obtain ⟨_, ⟨w, rfl⟩, equal⟩ := member
    exact ⟨w, (congrArg T.symm equal).symm.trans (T.symm_apply_apply (γ w))⟩
  have noPoint (z : Metric.sphere (0 : ℂ) 1) : k z ≠ o := by
    obtain ⟨w, same⟩ := source z
    change j (T.symm z) ≠ o
    rw [same]
    exact away w
  obtain ⟨K, compactK, interiorK, boundary⟩ := punctured_compact_round_chart_side o k
    (chart.comp T.symm.isOpenEmbedding) noPoint
  refine ⟨K, compactK, interiorK, ?_⟩
  intro p hp outside
  obtain ⟨z, same⟩ := boundary p hp outside
  obtain ⟨w, lift⟩ := source z
  refine ⟨w, ?_⟩
  change j (T.symm z) = p.1 at same
  rwa [lift] at same

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.punctured_compact_round_chart_side
#print axioms TwoAxisHelicoid.punctured_compact_jordan_chart_side
