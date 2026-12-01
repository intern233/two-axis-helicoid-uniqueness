import TwoAxisHelicoid.ContinuousSlabCatenoidLevel
import TwoAxisHelicoid.RegularMinimalCatenoidMaximum

/-!
The catenoid sweep: Colding–Minicozzi I, Corollary A.11.

Let a compact piece `K` of a minimal surface lie in the thin slab around a
continuously moving centre `c t`, `t ∈ [0,1]`. Suppose `K` lies outside the
catenoid level `B` of the initial centre, and the frontier of `K` stays
outside that level of every centre. Then `K` stays outside the level `B` of
every centre. In particular it avoids the ball of radius `B` about `c 1`, and
the vertical line through `c 1`. "No first touching": the first parameter at
which the truncated level reaches `B` yields an interior minimum of the
catenoid leaf scale at a point of the thin catenoid cone, where the scale is
locally constant (CM Lemma A.8, `minimal_manifold_catenoid_parameter_extremum`).
The level set is then open and closed in the connected noncompact surface, a
contradiction.

Reuses `truncatedCatenoidLevel`, `continuous_truncated_catenoid_on_slab`
(ContinuousSlabCatenoidLevel), `thin_slab_outside_ball_in_catenoid_cone`,
`catenoidLeafScale_le_physical_norm`, `physical_norm_catenoid_radius`
(CatenoidRadialBounds) and `minimal_manifold_catenoid_parameter_extremum`
(RegularMinimalCatenoidMaximum).
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Filter Topology Function Metric
open scoped Topology

theorem truncatedCatenoidLevel_gt_iff {r B : ℝ} (gap : r<B) (P : Fin 3 → ℝ) :
    B<truncatedCatenoidLevel r P ↔ B<catenoidLeafScale P := by
  unfold truncatedCatenoidLevel
  rw [lt_max_iff]
  constructor
  · rintro (h|h)
    · exact absurd (gap.trans h) (lt_irrefl _)
    · exact h
  · exact Or.inr

theorem truncatedCatenoidLevel_ge_iff {r B : ℝ} (gap : r<B) (P : Fin 3 → ℝ) :
    B≤truncatedCatenoidLevel r P ↔ B≤catenoidLeafScale P := by
  unfold truncatedCatenoidLevel
  rw [le_max_iff]
  constructor
  · rintro (h|h)
    · exact absurd (gap.trans_le h) (lt_irrefl _)
    · exact h
  · exact Or.inr

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]

/-- **Catenoid sweep** (CM I, Corollary A.11): a compact minimal piece in the
thin slab which starts outside the catenoid level `B` of a moving centre, and
whose frontier never reaches that level, never reaches it. -/
theorem catenoid_sweep_projection_avoidance [PreconnectedSpace M] [NoncompactSpace M]
    {Y : M → Fin 3 → ℝ} (continuousY : Continuous Y)
    (regular : ∀ q,RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    {K : Set M} (compactK : IsCompact K) {c : ℝ → Fin 3 → ℝ} (continuousC : Continuous c)
    {r B : ℝ} (positive : 0<r) (gap : r<B)
    (thin : ∀ t∈Icc (0:ℝ) 1,∀ q∈K,|(Y q-c t) 2|≤r/100)
    (start : ∀ q∈K,B<catenoidLeafScale (Y q-c 0))
    (edge : ∀ t∈Icc (0:ℝ) 1,∀ q∈frontier K,B<catenoidLeafScale (Y q-c t)) :
    ∀ t∈Icc (0:ℝ) 1,∀ q∈K,B<catenoidLeafScale (Y q-c t) := by
  let L : ℝ × M → ℝ := fun p => truncatedCatenoidLevel r (Y p.2-c p.1)
  let A : Set (ℝ × M) := Icc (0:ℝ) 1 ×ˢ K
  have compactA : IsCompact A := isCompact_Icc.prod compactK
  have contL : ContinuousOn L A := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_truncated_catenoid_on_slab (Y := fun p : A => Y p.1.2-c p.1.1)
      ((continuousY.comp (continuous_snd.comp continuous_subtype_val)).sub
        (continuousC.comp (continuous_fst.comp continuous_subtype_val)))
      positive (fun p => thin p.1.1 p.2.1 p.1.2 p.2.2)
  by_contra bad
  push Not at bad
  obtain ⟨t₀,ht₀,q₀,hq₀,le₀⟩ := bad
  -- the compact set of bad parameter pairs and its first parameter
  let S := A∩L ⁻¹' Iic B
  have closedS : IsClosed S :=
    contL.preimage_isClosed_of_isClosed compactA.isClosed isClosed_Iic
  have compactS : IsCompact S := compactA.of_isClosed_subset closedS inter_subset_left
  have memS : (t₀,q₀)∈S := ⟨⟨ht₀,hq₀⟩,show truncatedCatenoidLevel r (Y q₀-c t₀)≤B from
    max_le gap.le le₀⟩
  let T := Prod.fst '' S
  have compactT : IsCompact T := compactS.image continuous_fst
  have nonemptyT : T.Nonempty := ⟨t₀,(t₀,q₀),memS,rfl⟩
  obtain ⟨⟨τ,qs⟩,hS,hτ⟩ := compactT.sInf_mem nonemptyT
  have hτ' : τ=sInf T := hτ
  have lowerT : ∀ t∈T,τ≤t := fun t ht => by
    rw [hτ']
    exact csInf_le compactT.bddBelow ht
  have hτI : τ∈Icc (0:ℝ) 1 := hS.1.1
  have hqsK : qs∈K := hS.1.2
  have Lτ : L (τ,qs)≤B := hS.2
  have τpos : 0<τ := by
    rcases hτI.1.lt_or_eq with h|h
    · exact h
    · exfalso
      have big := (truncatedCatenoidLevel_gt_iff gap _).mpr (start qs hqsK)
      rw [← h] at Lτ
      exact absurd Lτ (not_le.mpr big)
  -- before the first parameter the level stays above `B`
  have before : ∀ t∈Ico (0:ℝ) τ,∀ q∈K,B<L (t,q) := by
    intro t ht q hq
    by_contra hle
    push Not at hle
    have tT : t∈T := ⟨(t,q),⟨⟨⟨ht.1,ht.2.le.trans hτI.2⟩,hq⟩,hle⟩,rfl⟩
    exact absurd (lowerT t tT) (not_le.mpr ht.2)
  -- hence at the first parameter it is at least `B` on all of `K`
  have atτ : ∀ q∈K,B≤L (τ,q) := by
    intro q hq
    have contq : ContinuousOn (fun t => L (t,q)) (Icc (0:ℝ) 1) :=
      contL.comp (continuous_id.prodMk continuous_const).continuousOn (fun t ht => ⟨ht,hq⟩)
    have within : ContinuousWithinAt (fun t => L (t,q)) (Iio τ) τ :=
      (contq τ hτI).mono_of_mem_nhdsWithin
        (mem_of_superset (Ioo_mem_nhdsLT τpos) fun t ht => ⟨ht.1.le,ht.2.le.trans hτI.2⟩)
    exact ge_of_tendsto within.tendsto
      (mem_of_superset (Ioo_mem_nhdsLT τpos) fun t ht => (before t ⟨ht.1.le,ht.2⟩ q hq).le)
  -- the touching set is open and closed
  let Z := K∩{q | L (τ,q)=B}
  have contK : ContinuousOn (fun q => L (τ,q)) K :=
    contL.comp (continuous_const.prodMk continuous_id).continuousOn (fun q hq => ⟨hτI,hq⟩)
  have closedZ : IsClosed Z :=
    contK.preimage_isClosed_of_isClosed compactK.isClosed isClosed_singleton
  have interiorZ : Z⊆interior K := by
    intro q hq
    have notFrontier : q∉frontier K := fun hf => by
      have big := (truncatedCatenoidLevel_gt_iff gap _).mpr (edge τ hτI q hf)
      have eq : L (τ,q)=B := hq.2
      exact big.ne' eq
    rw [compactK.isClosed.frontier_eq] at notFrontier
    by_contra hint
    exact notFrontier ⟨hq.1,hint⟩
  have openZ : IsOpen Z := by
    rw [isOpen_iff_mem_nhds]
    intro q hq
    have Kn : K∈𝓝 q := mem_interior_iff_mem_nhds.mp (interiorZ hq)
    have hL : L (τ,q)=B := hq.2
    have eqB : catenoidLeafScale (Y q-c τ)=B := by
      have hs : B≤catenoidLeafScale (Y q-c τ) := (truncatedCatenoidLevel_ge_iff gap _).mp hL.ge
      have hs' : catenoidLeafScale (Y q-c τ)≤B := le_trans (le_max_right _ _) hL.le
      exact le_antisymm hs' hs
    have outside : r≤‖coordinateToEuclidean (Y q-c τ)‖ :=
      (gap.trans_le (eqB.symm.le.trans (catenoidLeafScale_le_physical_norm _))).le
    have cone := thin_slab_outside_ball_in_catenoid_cone positive (thin τ hτI q hq.1) outside
    have localMin : IsLocalMin (fun q' => catenoidLeafScale (Y q'-c τ)) q := by
      filter_upwards [Kn] with q' hq'
      show catenoidLeafScale (Y q-c τ)≤catenoidLeafScale (Y q'-c τ)
      rw [eqB]
      exact (truncatedCatenoidLevel_ge_iff gap _).mp (atτ q' hq')
    have constant :=
      minimal_manifold_catenoid_parameter_extremum regular minimal cone (Or.inl localMin)
    filter_upwards [Kn,constant] with q' hq' hc
    refine ⟨hq',?_⟩
    show max r (catenoidLeafScale (Y q'-c τ))=B
    rw [hc,eqB]
    exact max_eq_right gap.le
  have nonemptyZ : Z.Nonempty := ⟨qs,hqsK,le_antisymm Lτ (atτ qs hqsK)⟩
  have univZ := IsClopen.eq_univ ⟨closedZ,openZ⟩ nonemptyZ
  have Kuniv : (univ : Set M)⊆K := fun q _ => by
    have hq : q∈Z := by
      rw [univZ]
      exact mem_univ q
    exact hq.1
  exact noncompact_univ M (compactK.of_isClosed_subset isClosed_univ Kuniv)

/-- After the sweep the piece avoids the ball of radius `B` about the final
centre, and its horizontal distance to the vertical line through that centre
is controlled (CM I, Corollary A.11). -/
theorem catenoid_sweep_ball_avoidance [PreconnectedSpace M] [NoncompactSpace M]
    {Y : M → Fin 3 → ℝ} (continuousY : Continuous Y)
    (regular : ∀ q,RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    {K : Set M} (compactK : IsCompact K) {c : ℝ → Fin 3 → ℝ} (continuousC : Continuous c)
    {r B : ℝ} (positive : 0<r) (gap : r<B)
    (thin : ∀ t∈Icc (0:ℝ) 1,∀ q∈K,|(Y q-c t) 2|≤r/100)
    (start : ∀ q∈K,B<catenoidLeafScale (Y q-c 0))
    (edge : ∀ t∈Icc (0:ℝ) 1,∀ q∈frontier K,B<catenoidLeafScale (Y q-c t)) :
    ∀ q∈K,B<‖coordinateToEuclidean (Y q-c 1)‖ ∧
      B^2-(r/100)^2<catenoidSpatialRadius (Y q-c 1)^2 := by
  intro q hq
  have one : (1:ℝ)∈Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have h := catenoid_sweep_projection_avoidance continuousY regular minimal compactK continuousC
    positive gap thin start edge 1 one q hq
  have n1 : B<‖coordinateToEuclidean (Y q-c 1)‖ := h.trans_le (catenoidLeafScale_le_physical_norm _)
  refine ⟨n1,?_⟩
  have sq := physical_norm_catenoid_radius (Y q-c 1)
  have th := thin 1 one q hq
  have h2 : ((Y q-c 1) 2)^2≤(r/100)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) th 2
  have hB : B^2<‖coordinateToEuclidean (Y q-c 1)‖^2 := by
    have b0 : 0<B := positive.trans gap
    nlinarith
  linarith

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.truncatedCatenoidLevel_gt_iff
#print axioms TwoAxisHelicoid.truncatedCatenoidLevel_ge_iff
#print axioms TwoAxisHelicoid.catenoid_sweep_projection_avoidance
#print axioms TwoAxisHelicoid.catenoid_sweep_ball_avoidance
