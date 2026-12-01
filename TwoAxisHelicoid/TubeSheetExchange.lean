import TwoAxisHelicoid.Vendor.Plateau.Geometry.MinimalSurface.Plateau.LocalAreaMinimality
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Measure.Area.LocalReparametrization

/-!
The sheet-exchange competitor: the shared core of the exchange arguments.

Let `u : ℂ → M` be a metric-Lipschitz disk map. Let `A₁`, `A₂` be open parameter
regions with disjoint closures and null frontiers. Let `τ : Ā₁ → Ā₂` be bi-Lipschitz
with inverse `σ`, such that the two sheets agree on the frontiers:
`u ∘ τ = u` on `∂A₁` and `u ∘ σ = u` on `∂A₂`.

For example, two graphical sheets over the same planar domain `G` whose graphs
agree on `∂G` (a closed nodal domain of `u₁ - u₂`) satisfy this, with
`τ = φ₂ ∘ φ₁⁻¹` for the graph parametrizations `φᵢ`.

The **exchanged map** `sheetExchange u A₁ A₂ τ σ` uses `u ∘ τ` on `A₁`, `u ∘ σ` on
`A₂`, and `u` elsewhere. It lives on the **same** parameter domain and satisfies:
* it equals `u` off `A₁ ∪ A₂`, in particular on every sphere avoiding them
  (`sheetExchange_of_not_mem`);
* it is metric-Lipschitz (`sheetExchange_lipschitz`), by piecewise gluing over
  the three closed pieces `Ā₁`, `Ā₂`, `(A₁ ∪ A₂)ᶜ` (`riemannian_lipschitz_of_closed_cover`,
  via a sup argument along segments, `riemannian_unit_interval_bound`);
* it has the **same area** on every measurable set containing `A₁ ∪ A₂`
  (`sheetExchange_area`), by the vendored bi-Lipschitz change of variables
  `riemannianArea_precomp_on`.

For an F6/Morrey disk, the exchanged map is therefore again locally
area-minimizing on any parameter ball containing `A₁ ∪ A₂`
(`IsMorreyDisk.sheetExchange_area_le`). So a strict local improvement of the
exchanged map (fold rounding along the exchanged crossing) contradicts the
minimality of the original disk.

The **nested** variant (`sheetCollapse`, with `Ā₂ ⊆ A₁`) removes the annulus
`A₁ \ Ā₂`. It drops the area by the area of that annulus
(`sheetCollapse_area`), so positive annulus area directly contradicts Morrey
minimality (`IsMorreyDisk.sheetCollapse_annulus_area_eq_zero`). This is the
Meeks–Yau case of nested closed double curves, with no fold rounding needed.

The planar topology that produces `τ` (bi-Lipschitz correspondence of the two
regions) is an input here.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Function Manifold Bundle MeasureTheory Topology Metric
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Topology
open scoped Topology ContDiff Manifold NNReal ENNReal

section ExchangeDef

variable {M : Type*}

open Classical in
/-- Exchange of two sheets: `u ∘ τ` on `A₁`, `u ∘ σ` on `A₂`, and `u` elsewhere. -/
def sheetExchange (u : ℂ → M) (A₁ A₂ : Set ℂ) (τ σ : ℂ → ℂ) (z : ℂ) : M :=
  if z∈A₁ then u (τ z) else if z∈A₂ then u (σ z) else u z

theorem sheetExchange_of_mem_left {u : ℂ → M} {A₁ A₂ : Set ℂ} {τ σ : ℂ → ℂ} {z : ℂ}
    (hz : z∈A₁) : sheetExchange u A₁ A₂ τ σ z=u (τ z) := by
  simp [sheetExchange,hz]

theorem sheetExchange_of_mem_right {u : ℂ → M} {A₁ A₂ : Set ℂ} {τ σ : ℂ → ℂ} {z : ℂ}
    (hz₁ : z∉A₁) (hz : z∈A₂) : sheetExchange u A₁ A₂ τ σ z=u (σ z) := by
  simp [sheetExchange,hz₁,hz]

theorem sheetExchange_of_not_mem {u : ℂ → M} {A₁ A₂ : Set ℂ} {τ σ : ℂ → ℂ} {z : ℂ}
    (hz₁ : z∉A₁) (hz₂ : z∉A₂) : sheetExchange u A₁ A₂ τ σ z=u z := by
  simp [sheetExchange,hz₁,hz₂]

open Classical in
/-- The nested collapse: `u ∘ τ` on `A₁` (where `τ` maps `A₁` onto `A₂ ⊆ A₁`),
`u` elsewhere. -/
def sheetCollapse (u : ℂ → M) (A₁ : Set ℂ) (τ : ℂ → ℂ) (z : ℂ) : M :=
  if z∈A₁ then u (τ z) else u z

end ExchangeDef

section Exchange

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M]

omit [FiniteDimensional ℝ E] [T3Space M] in
/-- From star-shaped local bounds to the global bound along `[0,1]` (no
continuity needed): a sup argument. -/
theorem riemannian_unit_interval_bound (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {F : ℝ → M} {L : ℝ≥0∞}
    (loc : ∀ t₀∈Icc (0:ℝ) 1,∃ δ>0,∀ t∈Icc (0:ℝ) 1,|t-t₀|<δ →
      riemannianEDistOf g (F t₀) (F t)≤ENNReal.ofReal |t-t₀| *L) :
    ∀ t∈Icc (0:ℝ) 1,riemannianEDistOf g (F 0) (F t)≤ENNReal.ofReal t*L := by
  set A : Set ℝ := {a | a∈Icc (0:ℝ) 1 ∧
    ∀ s∈Icc (0:ℝ) a,riemannianEDistOf g (F 0) (F s)≤ENNReal.ofReal s*L} with hA
  have h0 : (0:ℝ)∈A := ⟨⟨le_rfl,zero_le_one⟩,fun s hs => by
    have hs0 : s=0 := le_antisymm hs.2 hs.1
    rw [hs0,riemannianEDistOf_self]
    exact zero_le⟩
  have hbdd : BddAbove A := ⟨1,fun a ha => ha.1.2⟩
  set T := sSup A with hT
  have hT0 : 0≤T := le_csSup hbdd h0
  have hT1 : T≤1 := csSup_le ⟨0,h0⟩ (fun a ha => ha.1.2)
  have below : ∀ s∈Icc (0:ℝ) T,s<T → riemannianEDistOf g (F 0) (F s)≤ENNReal.ofReal s*L := by
    intro s hs hsT
    obtain ⟨a,ha,hsa⟩ := exists_lt_of_lt_csSup ⟨0,h0⟩ hsT
    exact ha.2 s ⟨hs.1,hsa.le⟩
  have atT : riemannianEDistOf g (F 0) (F T)≤ENNReal.ofReal T*L := by
    rcases eq_or_lt_of_le hT0 with hT'|hT'
    · rw [← hT',riemannianEDistOf_self]
      exact zero_le
    · obtain ⟨δ,δpos,hδ⟩ := loc T ⟨hT0,hT1⟩
      set s := max 0 (T-δ/2) with hs
      have hs0 : 0≤s := le_max_left _ _
      have hsT : s<T := max_lt hT' (by linarith)
      have hsI : s∈Icc (0:ℝ) 1 := ⟨hs0,by linarith⟩
      have hle : T-δ/2≤s := le_max_right _ _
      have hclose : |s-T|<δ := by
        rw [abs_sub_comm,abs_of_pos (by linarith)]
        linarith
      have h1 := below s ⟨hs0,hsT.le⟩ hsT
      have h2 := hδ s hsI hclose
      rw [riemannianEDistOf_comm] at h2
      calc riemannianEDistOf g (F 0) (F T)
          ≤ riemannianEDistOf g (F 0) (F s)+riemannianEDistOf g (F s) (F T) :=
            riemannianEDistOf_triangle g _ _ _
        _ ≤ ENNReal.ofReal s*L+ENNReal.ofReal |s-T| *L := add_le_add h1 h2
        _ = ENNReal.ofReal T*L := by
            rw [← add_mul,← ENNReal.ofReal_add hs0 (abs_nonneg _),abs_sub_comm,
              abs_of_pos (by linarith)]
            congr 2
            ring
  have hTA : T∈A := ⟨⟨hT0,hT1⟩,fun s hs => by
    rcases eq_or_lt_of_le hs.2 with h|h
    · rw [h]
      exact atT
    · exact below s hs h⟩
  have hT1' : T=1 := by
    by_contra hne
    have hlt : T<1 := lt_of_le_of_ne hT1 hne
    obtain ⟨δ,δpos,hδ⟩ := loc T ⟨hT0,hT1⟩
    set t := min 1 (T+δ/2) with ht
    have htT : T<t := lt_min hlt (by linarith)
    have ht1 : t≤1 := min_le_left _ _
    have htA : t∈A := ⟨⟨by linarith,ht1⟩,fun s hs => by
      rcases le_or_gt s T with h|h
      · exact hTA.2 s ⟨hs.1,h⟩
      · have hsI : s∈Icc (0:ℝ) 1 := ⟨hs.1,hs.2.trans ht1⟩
        have hst : s≤T+δ/2 := hs.2.trans (min_le_right _ _)
        have hclose : |s-T|<δ := by
          rw [abs_of_pos (by linarith)]
          linarith
        have h2 := hδ s hsI hclose
        calc riemannianEDistOf g (F 0) (F s)
            ≤ riemannianEDistOf g (F 0) (F T)+riemannianEDistOf g (F T) (F s) :=
              riemannianEDistOf_triangle g _ _ _
          _ ≤ ENNReal.ofReal T*L+ENNReal.ofReal |s-T| *L := add_le_add atT h2
          _ = ENNReal.ofReal s*L := by
              rw [← add_mul,← ENNReal.ofReal_add hT0 (abs_nonneg _),abs_of_pos (by linarith)]
              congr 2
              ring⟩
    have := le_csSup hbdd htA
    linarith
  intro t ht
  exact hTA.2 t ⟨ht.1,by rw [hT1']; exact ht.2⟩

omit [FiniteDimensional ℝ E] [T3Space M] in
/-- **Piecewise gluing of metric-Lipschitz maps.** If `ℂ` is covered by finitely
many closed sets on each of which `f` agrees with an `L`-Lipschitz map, then `f`
is `L`-Lipschitz. -/
theorem riemannian_lipschitz_of_closed_cover (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {ι : Type*} [Finite ι] {K : ι → Set ℂ} (hK : ∀ i,IsClosed (K i)) (cover : ∀ z,∃ i,z∈K i)
    {f : ℂ → M} {F : ι → ℂ → M} (agree : ∀ i,∀ z∈K i,f z=F i z) {L : ℝ≥0}
    (lip : ∀ i x y,riemannianEDistOf g (F i x) (F i y)≤(L : ℝ≥0∞)*edist x y) :
    ∀ x y,riemannianEDistOf g (f x) (f y)≤(L : ℝ≥0∞)*edist x y := by
  intro x y
  set p : ℝ → ℂ := fun t => x+(t:ℂ)*(y-x) with hp
  have pcont : Continuous p := by
    rw [hp]
    fun_prop
  have hpd : ∀ s t : ℝ,edist (p s) (p t)=ENNReal.ofReal |s-t| *edist x y := by
    intro s t
    rw [edist_dist,edist_dist,dist_eq_norm,dist_eq_norm,← ENNReal.ofReal_mul (abs_nonneg _)]
    congr 1
    have e : p s-p t=((s-t : ℝ) : ℂ)*(y-x) := by
      simp only [hp]
      push_cast
      ring
    rw [e,norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_sub_rev y x]
  have loc : ∀ t₀∈Icc (0:ℝ) 1,∃ δ>0,∀ t∈Icc (0:ℝ) 1,|t-t₀|<δ →
      riemannianEDistOf g (f (p t₀)) (f (p t))≤ENNReal.ofReal |t-t₀| *((L : ℝ≥0∞)*edist x y) := by
    intro t₀ _
    have ev : ∀ᶠ t in 𝓝 t₀,∀ i,p t∈K i → p t₀∈K i := by
      rw [Filter.eventually_all]
      intro i
      by_cases hi : p t₀∈K i
      · exact Filter.Eventually.of_forall fun _ _ => hi
      · exact Filter.mem_of_superset
          (pcont.continuousAt.preimage_mem_nhds ((hK i).isOpen_compl.mem_nhds hi))
          (fun t ht h => absurd h ht)
    obtain ⟨δ,δpos,hδ⟩ := Metric.eventually_nhds_iff.mp ev
    refine ⟨δ,δpos,fun t _ ht => ?_⟩
    obtain ⟨i,hi⟩ := cover (p t)
    have hi₀ := hδ (show dist t t₀<δ by rwa [Real.dist_eq]) i hi
    rw [agree i _ hi₀,agree i _ hi]
    calc riemannianEDistOf g (F i (p t₀)) (F i (p t)) ≤ (L : ℝ≥0∞)*edist (p t₀) (p t) := lip i _ _
      _ = ENNReal.ofReal |t-t₀| *((L : ℝ≥0∞)*edist x y) := by
          rw [hpd,abs_sub_comm]
          ring
  have key := riemannian_unit_interval_bound g (F := fun t => f (p t)) loc 1 ⟨zero_le_one,le_rfl⟩
  have e0 : p 0=x := by simp [hp]
  have e1 : p 1=y := by simp [hp]
  simp only [e0,e1,ENNReal.ofReal_one,one_mul] at key
  exact key

omit [FiniteDimensional ℝ E] [T3Space M] in
/-- **The exchanged map is metric-Lipschitz.** -/
theorem sheetExchange_lipschitz (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {u : ℂ → M} {C : ℝ≥0} (hu : ∀ x y,riemannianEDistOf g (u x) (u y)≤(C : ℝ≥0∞)*edist x y)
    {A₁ A₂ : Set ℂ} (o₁ : IsOpen A₁) (o₂ : IsOpen A₂) (disj : Disjoint (closure A₁) (closure A₂))
    {τ σ : ℂ → ℂ} {K K' : ℝ≥0} (hτ : LipschitzWith K τ) (hσ : LipschitzWith K' σ)
    (front₁ : ∀ z∈frontier A₁,u (τ z)=u z) (front₂ : ∀ z∈frontier A₂,u (σ z)=u z) :
    ∀ x y,riemannianEDistOf g (sheetExchange u A₁ A₂ τ σ x) (sheetExchange u A₁ A₂ τ σ y)≤
      ((max C (max (C*K) (C*K')) : ℝ≥0) : ℝ≥0∞)*edist x y := by
  set Lm : ℝ≥0 := max C (max (C*K) (C*K')) with hLm
  have lipτ : ∀ x y,riemannianEDistOf g (u (τ x)) (u (τ y))≤(Lm : ℝ≥0∞)*edist x y := by
    intro x y
    calc riemannianEDistOf g (u (τ x)) (u (τ y)) ≤ (C : ℝ≥0∞)*edist (τ x) (τ y) := hu _ _
      _ ≤ (C : ℝ≥0∞)*((K : ℝ≥0∞)*edist x y) := by gcongr; exact hτ x y
      _ = ((C*K : ℝ≥0) : ℝ≥0∞)*edist x y := by push_cast; ring
      _ ≤ (Lm : ℝ≥0∞)*edist x y := by
          gcongr
          exact (le_max_left _ _).trans (le_max_right _ _)
  have lipσ : ∀ x y,riemannianEDistOf g (u (σ x)) (u (σ y))≤(Lm : ℝ≥0∞)*edist x y := by
    intro x y
    calc riemannianEDistOf g (u (σ x)) (u (σ y)) ≤ (C : ℝ≥0∞)*edist (σ x) (σ y) := hu _ _
      _ ≤ (C : ℝ≥0∞)*((K' : ℝ≥0∞)*edist x y) := by gcongr; exact hσ x y
      _ = ((C*K' : ℝ≥0) : ℝ≥0∞)*edist x y := by push_cast; ring
      _ ≤ (Lm : ℝ≥0∞)*edist x y := by
          gcongr
          exact (le_max_right _ _).trans (le_max_right _ _)
  have lipu : ∀ x y,riemannianEDistOf g (u x) (u y)≤(Lm : ℝ≥0∞)*edist x y := by
    intro x y
    refine (hu x y).trans ?_
    gcongr
    exact le_max_left _ _
  have notA₂ : ∀ z∈closure A₁,z∉A₂ := fun z hz hz₂ =>
    Set.disjoint_left.mp disj hz (subset_closure hz₂)
  have notA₁ : ∀ z∈closure A₂,z∉A₁ := fun z hz hz₁ =>
    Set.disjoint_left.mp disj (subset_closure hz₁) hz
  let Kc : Fin 3 → Set ℂ := ![closure A₁,closure A₂,(A₁∪A₂)ᶜ]
  let Fc : Fin 3 → ℂ → M := ![fun z => u (τ z),fun z => u (σ z),u]
  have hK : ∀ i,IsClosed (Kc i) := by
    intro i
    fin_cases i
    · exact isClosed_closure
    · exact isClosed_closure
    · exact (o₁.union o₂).isClosed_compl
  have cover : ∀ z,∃ i,z∈Kc i := by
    intro z
    by_cases h₁ : z∈A₁
    · exact ⟨0,subset_closure h₁⟩
    by_cases h₂ : z∈A₂
    · exact ⟨1,subset_closure h₂⟩
    exact ⟨2,fun h => h.elim h₁ h₂⟩
  have agree : ∀ i,∀ z∈Kc i,sheetExchange u A₁ A₂ τ σ z=Fc i z := by
    intro i
    fin_cases i
    · intro z hz
      show sheetExchange u A₁ A₂ τ σ z=u (τ z)
      by_cases h₁ : z∈A₁
      · exact sheetExchange_of_mem_left h₁
      · have hf : z∈frontier A₁ := by
          rw [o₁.frontier_eq]
          exact ⟨hz,h₁⟩
        rw [sheetExchange_of_not_mem h₁ (notA₂ z hz),front₁ z hf]
    · intro z hz
      show sheetExchange u A₁ A₂ τ σ z=u (σ z)
      by_cases h₂ : z∈A₂
      · exact sheetExchange_of_mem_right (notA₁ z hz) h₂
      · have hf : z∈frontier A₂ := by
          rw [o₂.frontier_eq]
          exact ⟨hz,h₂⟩
        rw [sheetExchange_of_not_mem (notA₁ z hz) h₂,front₂ z hf]
    · intro z hz
      show sheetExchange u A₁ A₂ τ σ z=u z
      have h : z∉A₁ ∧ z∉A₂ := by
        simpa [Kc,not_or] using hz
      exact sheetExchange_of_not_mem h.1 h.2
  have lip : ∀ i x y,riemannianEDistOf g (Fc i x) (Fc i y)≤(Lm : ℝ≥0∞)*edist x y := by
    intro i
    fin_cases i
    · exact lipτ
    · exact lipσ
    · exact lipu
  exact riemannian_lipschitz_of_closed_cover g hK cover agree lip

omit [FiniteDimensional ℝ E] [T3Space M] in
/-- Splitting an area integral over a set containing two open regions with null
frontiers and disjoint closures. -/
theorem riemannianArea_split_regions (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {f : ℂ → M}
    {S : Set ℂ} (hS : MeasurableSet S) (hint : IntegrableOn (riemannianAreaDensity g f) S)
    {A₁ A₂ : Set ℂ} (o₁ : IsOpen A₁) (o₂ : IsOpen A₂) (disj : Disjoint (closure A₁) (closure A₂))
    (hsub : A₁∪A₂⊆S) (null₁ : volume (frontier A₁)=0) (null₂ : volume (frontier A₂)=0) :
    riemannianArea g f S=riemannianArea g f (S\(closure A₁∪closure A₂))+
      riemannianArea g f A₁+riemannianArea g f A₂ := by
  have hN : volume (frontier A₁∪frontier A₂)=0 := measure_union_null null₁ null₂
  have hae : S=ᵐ[volume] (S\(closure A₁∪closure A₂))∪(A₁∪A₂) := by
    refine Filter.eventuallyEqSet_iff.mpr ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hN] with z hz
    constructor
    · intro hzS
      by_cases hc : z∈closure A₁∪closure A₂
      · right
        rcases hc with hc|hc
        · by_contra hno
          apply hz
          left
          rw [o₁.frontier_eq]
          exact ⟨hc,fun h => hno (Or.inl h)⟩
        · by_contra hno
          apply hz
          right
          rw [o₂.frontier_eq]
          exact ⟨hc,fun h => hno (Or.inr h)⟩
      · exact Or.inl ⟨hzS,hc⟩
    · rintro (h|h)
      · exact h.1
      · exact hsub h
  have mA : MeasurableSet (A₁∪A₂) := (o₁.union o₂).measurableSet
  have mR : MeasurableSet (S\(closure A₁∪closure A₂)) :=
    hS.diff (isClosed_closure.measurableSet.union isClosed_closure.measurableSet)
  have dRA : Disjoint (S\(closure A₁∪closure A₂)) (A₁∪A₂) := by
    rw [Set.disjoint_left]
    rintro z ⟨_,hz⟩ hA
    exact hz (hA.elim (fun h => Or.inl (subset_closure h)) (fun h => Or.inr (subset_closure h)))
  have d12 : Disjoint A₁ A₂ := disj.mono subset_closure subset_closure
  have iR : IntegrableOn (riemannianAreaDensity g f) (S\(closure A₁∪closure A₂)) :=
    hint.mono_set sdiff_subset
  have i1 : IntegrableOn (riemannianAreaDensity g f) A₁ :=
    hint.mono_set (subset_union_left.trans hsub)
  have i2 : IntegrableOn (riemannianAreaDensity g f) A₂ :=
    hint.mono_set (subset_union_right.trans hsub)
  unfold riemannianArea
  rw [setIntegral_congr_set hae,setIntegral_union dRA mA iR (i1.union i2),
    setIntegral_union d12 o₂.measurableSet i1 i2,add_assoc]

/-- **The exchanged map has the same area.** -/
theorem sheetExchange_area (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {u : ℂ → M} {C : ℝ≥0} (hu : ∀ x y,riemannianEDistOf g (u x) (u y)≤(C : ℝ≥0∞)*edist x y)
    {A₁ A₂ : Set ℂ} (o₁ : IsOpen A₁) (o₂ : IsOpen A₂) (disj : Disjoint (closure A₁) (closure A₂))
    {τ σ : ℂ → ℂ} {K K' : ℝ≥0} (hτ : LipschitzWith K τ) (hσ : LipschitzWith K' σ)
    (front₁ : ∀ z∈frontier A₁,u (τ z)=u z) (front₂ : ∀ z∈frontier A₂,u (σ z)=u z)
    (στ : ∀ z∈A₁,σ (τ z)=z) (τσ : ∀ z∈A₂,τ (σ z)=z) (img : τ '' A₁=A₂)
    (null₁ : volume (frontier A₁)=0) (null₂ : volume (frontier A₂)=0)
    {S : Set ℂ} (hS : MeasurableSet S) [IsFiniteMeasure (volume.restrict S)] (hsub : A₁∪A₂⊆S) :
    riemannianArea g (sheetExchange u A₁ A₂ τ σ) S=riemannianArea g u S := by
  set w := sheetExchange u A₁ A₂ τ σ with hw
  have wLip := sheetExchange_lipschitz g hu o₁ o₂ disj hτ hσ front₁ front₂
  have img' : σ '' A₂=A₁ := by
    rw [← img,image_image]
    exact (Set.image_congr fun z hz => στ z hz).trans (image_id' A₁)
  have notA₂ : ∀ z∈A₁,z∉A₂ := fun z hz hz₂ =>
    Set.disjoint_left.mp disj (subset_closure hz) (subset_closure hz₂)
  rw [riemannianArea_split_regions g hS (integrableOn_riemannianAreaDensity_of_lipschitz g wLip S)
      o₁ o₂ disj hsub null₁ null₂,
    riemannianArea_split_regions g hS (integrableOn_riemannianAreaDensity_of_lipschitz g hu S)
      o₁ o₂ disj hsub null₁ null₂]
  -- outside the closures the maps agree near every point
  have hR : riemannianArea g w (S\(closure A₁∪closure A₂))=
      riemannianArea g u (S\(closure A₁∪closure A₂)) := by
    unfold riemannianArea
    apply setIntegral_congr_fun (hS.diff (isClosed_closure.measurableSet.union isClosed_closure.measurableSet))
    intro z hz
    have hopen : IsOpen (closure A₁∪closure A₂)ᶜ :=
      (isClosed_closure.union isClosed_closure).isOpen_compl
    apply riemannianAreaDensity_congr g
    filter_upwards [hopen.mem_nhds hz.2] with y hy
    have hy' : y∉closure A₁ ∧ y∉closure A₂ := by simpa [not_or] using hy
    exact sheetExchange_of_not_mem (fun h => hy'.1 (subset_closure h))
      (fun h => hy'.2 (subset_closure h))
  -- the two sheets trade areas
  have h1 : riemannianArea g w A₁=riemannianArea g u A₂ := by
    calc riemannianArea g w A₁=riemannianArea g (u ∘ τ) A₁ :=
          riemannianArea_congr_on_open g o₁ (fun z hz => sheetExchange_of_mem_left hz)
      _ = riemannianArea g u (τ '' A₁) := riemannianArea_precomp_on g hu o₁ (hτ.lipschitzOnWith)
          (fun x hx y hy => by
            calc edist x y=edist (σ (τ x)) (σ (τ y)) := by rw [στ x hx,στ y hy]
              _ ≤ (K' : ℝ≥0∞)*edist (τ x) (τ y) := hσ _ _)
      _ = riemannianArea g u A₂ := by rw [img]
  have h2 : riemannianArea g w A₂=riemannianArea g u A₁ := by
    calc riemannianArea g w A₂=riemannianArea g (u ∘ σ) A₂ :=
          riemannianArea_congr_on_open g o₂ (fun z hz =>
            sheetExchange_of_mem_right (fun h => notA₂ z h hz) hz)
      _ = riemannianArea g u (σ '' A₂) := riemannianArea_precomp_on g hu o₂ (hσ.lipschitzOnWith)
          (fun x hx y hy => by
            calc edist x y=edist (τ (σ x)) (τ (σ y)) := by rw [τσ x hx,τσ y hy]
              _ ≤ (K : ℝ≥0∞)*edist (σ x) (σ y) := hτ _ _)
      _ = riemannianArea g u A₁ := by rw [img']
  rw [hR,h1,h2]
  ring

/-- **Exchange competitors of Morrey disks are again area-minimizing** on any
interior parameter ball containing both regions: their area is a lower bound for
every Lipschitz competitor with the same sphere values. -/
theorem IsMorreyDisk.sheetExchange_area_le {g : SmoothRiemannianMetric 𝓘(ℝ, E) M}
    {γ : freeLoop M} {q : C(closedDisk, M)} (hq : IsMorreyDisk g γ q) {Kq : ℝ≥0}
    (hqLip : ∀ z z',riemannianEDistOf g (q z) (q z')≤(Kq : ℝ≥0∞)*edist z z')
    {A₁ A₂ : Set ℂ} (o₁ : IsOpen A₁) (o₂ : IsOpen A₂) (disj : Disjoint (closure A₁) (closure A₂))
    {τ σ : ℂ → ℂ} {K K' : ℝ≥0} (hτ : LipschitzWith K τ) (hσ : LipschitzWith K' σ)
    (front₁ : ∀ z∈frontier A₁,diskExtension q (τ z)=diskExtension q z)
    (front₂ : ∀ z∈frontier A₂,diskExtension q (σ z)=diskExtension q z)
    (στ : ∀ z∈A₁,σ (τ z)=z) (τσ : ∀ z∈A₂,τ (σ z)=z) (img : τ '' A₁=A₂)
    (null₁ : volume (frontier A₁)=0) (null₂ : volume (frontier A₂)=0)
    {b : ℂ} {r : ℝ} (hbr : ‖b‖+r<1) (hsub : A₁∪A₂⊆ball b r)
    {v : ℂ → M} {L : ℝ≥0}
    (hv : ∀ z∈closedBall b r,∀ z'∈closedBall b r,
      riemannianEDistOf g (v z) (v z')≤(L : ℝ≥0∞)*edist z z')
    (heq : ∀ z∈sphere b r,v z=sheetExchange (diskExtension q) A₁ A₂ τ σ z) :
    riemannianArea g (sheetExchange (diskExtension q) A₁ A₂ τ σ) (closedBall b r)≤
      riemannianArea g v (closedBall b r) := by
  have hu := diskExtension_riemannian_lipschitz g hqLip
  have hfin : IsFiniteMeasure (volume.restrict (closedBall b r)) :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall b r).measure_lt_top.ne
  rw [sheetExchange_area g hu o₁ o₂ disj hτ hσ front₁ front₂ στ τσ img null₁ null₂
    measurableSet_closedBall (hsub.trans ball_subset_closedBall)]
  refine hq.area_closedBall_le_of_eqOn_sphere hqLip hbr hv fun z hz => ?_
  have hz₁ : z∉A₁ := fun h => (ne_of_lt (mem_ball.mp (hsub (Or.inl h)))) (mem_sphere.mp hz)
  have hz₂ : z∉A₂ := fun h => (ne_of_lt (mem_ball.mp (hsub (Or.inr h)))) (mem_sphere.mp hz)
  rw [heq z hz,sheetExchange_of_not_mem hz₁ hz₂]

/-- **Nested collapse removes the annulus area.** -/
theorem sheetCollapse_area (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {u : ℂ → M} {C : ℝ≥0} (hu : ∀ x y,riemannianEDistOf g (u x) (u y)≤(C : ℝ≥0∞)*edist x y)
    {A₁ A₂ : Set ℂ} (o₁ : IsOpen A₁) (o₂ : IsOpen A₂) (nest : closure A₂⊆A₁)
    {τ σ : ℂ → ℂ} {K K' : ℝ≥0} (hτ : LipschitzWith K τ) (hσ : LipschitzWith K' σ)
    (front₁ : ∀ z∈frontier A₁,u (τ z)=u z) (στ : ∀ z∈A₁,σ (τ z)=z) (img : τ '' A₁=A₂)
    (null₁ : volume (frontier A₁)=0) (null₂ : volume (frontier A₂)=0)
    {S : Set ℂ} (hS : MeasurableSet S) [IsFiniteMeasure (volume.restrict S)] (hsub : A₁⊆S) :
    (∀ x y,riemannianEDistOf g (sheetCollapse u A₁ τ x) (sheetCollapse u A₁ τ y)≤
      ((max C (C*K) : ℝ≥0) : ℝ≥0∞)*edist x y) ∧
    riemannianArea g (sheetCollapse u A₁ τ) S=
      riemannianArea g u S-riemannianArea g u (A₁\closure A₂) := by
  set w := sheetCollapse u A₁ τ with hw
  -- Lipschitz by gluing `closure A₁` and `A₁ᶜ`
  have wLip : ∀ x y,riemannianEDistOf g (w x) (w y)≤((max C (C*K) : ℝ≥0) : ℝ≥0∞)*edist x y := by
    set Lm : ℝ≥0 := max C (C*K) with hLm
    let Kc : Fin 2 → Set ℂ := ![closure A₁,A₁ᶜ]
    let Fc : Fin 2 → ℂ → M := ![fun z => u (τ z),u]
    have hK : ∀ i,IsClosed (Kc i) := by
      intro i
      fin_cases i
      · exact isClosed_closure
      · exact o₁.isClosed_compl
    have cover : ∀ z,∃ i,z∈Kc i := by
      intro z
      by_cases h₁ : z∈A₁
      · exact ⟨0,subset_closure h₁⟩
      · exact ⟨1,h₁⟩
    have agree : ∀ i,∀ z∈Kc i,w z=Fc i z := by
      intro i
      fin_cases i
      · intro z hz
        show w z=u (τ z)
        by_cases h₁ : z∈A₁
        · simp [hw,sheetCollapse,h₁]
        · have hf : z∈frontier A₁ := by
            rw [o₁.frontier_eq]
            exact ⟨hz,h₁⟩
          simp only [hw,sheetCollapse,h₁,ite_false]
          exact (front₁ z hf).symm
      · intro z hz
        show w z=u z
        have h₁ : z∉A₁ := hz
        simp [hw,sheetCollapse,h₁]
    have lip : ∀ i x y,riemannianEDistOf g (Fc i x) (Fc i y)≤(Lm : ℝ≥0∞)*edist x y := by
      intro i
      fin_cases i
      · intro x y
        show riemannianEDistOf g (u (τ x)) (u (τ y))≤(Lm : ℝ≥0∞)*edist x y
        calc riemannianEDistOf g (u (τ x)) (u (τ y)) ≤ (C : ℝ≥0∞)*edist (τ x) (τ y) := hu _ _
          _ ≤ (C : ℝ≥0∞)*((K : ℝ≥0∞)*edist x y) := by gcongr; exact hτ x y
          _ = ((C*K : ℝ≥0) : ℝ≥0∞)*edist x y := by push_cast; ring
          _ ≤ (Lm : ℝ≥0∞)*edist x y := by
              gcongr
              exact le_max_right _ _
      · intro x y
        show riemannianEDistOf g (u x) (u y)≤(Lm : ℝ≥0∞)*edist x y
        refine (hu x y).trans ?_
        gcongr
        exact le_max_left _ _
    exact riemannian_lipschitz_of_closed_cover g hK cover agree lip
  refine ⟨wLip,?_⟩
  -- areas: split `S` along `A₁` (null frontier), then `A₁` along `closure A₂`
  have hfr : volume (frontier A₁)=0 := null₁
  have hint : ∀ f : ℂ → M,(∀ x y,riemannianEDistOf g (f x) (f y)≤
      ((max C (C*K) : ℝ≥0) : ℝ≥0∞)*edist x y) → IntegrableOn (riemannianAreaDensity g f) S :=
    fun f hf => integrableOn_riemannianAreaDensity_of_lipschitz g hf S
  have huLip : ∀ x y,riemannianEDistOf g (u x) (u y)≤((max C (C*K) : ℝ≥0) : ℝ≥0∞)*edist x y :=
    fun x y => (hu x y).trans (by gcongr; exact le_max_left _ _)
  have split : ∀ f : ℂ → M,IntegrableOn (riemannianAreaDensity g f) S →
      riemannianArea g f S=riemannianArea g f (S\closure A₁)+riemannianArea g f A₁ := by
    intro f hf
    have hae : S=ᵐ[volume] (S\closure A₁)∪A₁ := by
      refine Filter.eventuallyEqSet_iff.mpr ?_
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hfr] with z hz
      constructor
      · intro hzS
        by_cases hc : z∈closure A₁
        · right
          by_contra hno
          apply hz
          rw [o₁.frontier_eq]
          exact ⟨hc,hno⟩
        · exact Or.inl ⟨hzS,hc⟩
      · rintro (h|h)
        · exact h.1
        · exact hsub h
    unfold riemannianArea
    rw [setIntegral_congr_set hae,setIntegral_union
      (Set.disjoint_left.mpr fun z hz h => hz.2 (subset_closure h)) o₁.measurableSet
      (hf.mono_set sdiff_subset) (hf.mono_set hsub)]
  rw [split w (hint w wLip),split u (hint u huLip)]
  have hR : riemannianArea g w (S\closure A₁)=riemannianArea g u (S\closure A₁) := by
    unfold riemannianArea
    apply setIntegral_congr_fun (hS.diff isClosed_closure.measurableSet)
    intro z hz
    apply riemannianAreaDensity_congr g
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hz.2] with y hy
    have hy' : y∉A₁ := fun h => hy (subset_closure h)
    simp [hw,sheetCollapse,hy']
  have hA : riemannianArea g w A₁=riemannianArea g u A₂ := by
    calc riemannianArea g w A₁=riemannianArea g (u ∘ τ) A₁ :=
          riemannianArea_congr_on_open g o₁ (fun z hz => by simp [hw,sheetCollapse,hz])
      _ = riemannianArea g u (τ '' A₁) := riemannianArea_precomp_on g hu o₁ (hτ.lipschitzOnWith)
          (fun x hx y hy => by
            calc edist x y=edist (σ (τ x)) (σ (τ y)) := by rw [στ x hx,στ y hy]
              _ ≤ (K' : ℝ≥0∞)*edist (τ x) (τ y) := hσ _ _)
      _ = riemannianArea g u A₂ := by rw [img]
  -- `A₁ = A₂ ∪ (A₁ \ closure A₂)` up to the null frontier of `A₂`
  have hsplitA : riemannianArea g u A₁=riemannianArea g u A₂+riemannianArea g u (A₁\closure A₂) := by
    have hae : A₁=ᵐ[volume] A₂∪(A₁\closure A₂) := by
      refine Filter.eventuallyEqSet_iff.mpr ?_
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp null₂] with z hz
      constructor
      · intro hz₁
        by_cases hc : z∈closure A₂
        · left
          by_contra hno
          apply hz
          rw [o₂.frontier_eq]
          exact ⟨hc,hno⟩
        · exact Or.inr ⟨hz₁,hc⟩
      · rintro (h|h)
        · exact nest (subset_closure h)
        · exact h.1
    have hi := hint u huLip
    unfold riemannianArea
    rw [setIntegral_congr_set hae,setIntegral_union
      (Set.disjoint_left.mpr fun z hz h => h.2 (subset_closure hz))
      (o₁.measurableSet.diff isClosed_closure.measurableSet)
      (hi.mono_set ((subset_closure.trans nest).trans hsub)) (hi.mono_set (sdiff_subset.trans hsub))]
  rw [hR,hA,hsplitA]
  ring

/-- **Nested double curves bound an annulus of zero area.** For a Morrey disk, a
nested collapse inside an interior parameter ball cannot remove positive area. -/
theorem IsMorreyDisk.sheetCollapse_annulus_area_eq_zero {g : SmoothRiemannianMetric 𝓘(ℝ, E) M}
    {γ : freeLoop M} {q : C(closedDisk, M)} (hq : IsMorreyDisk g γ q) {Kq : ℝ≥0}
    (hqLip : ∀ z z',riemannianEDistOf g (q z) (q z')≤(Kq : ℝ≥0∞)*edist z z')
    {A₁ A₂ : Set ℂ} (o₁ : IsOpen A₁) (o₂ : IsOpen A₂) (nest : closure A₂⊆A₁)
    {τ σ : ℂ → ℂ} {K K' : ℝ≥0} (hτ : LipschitzWith K τ) (hσ : LipschitzWith K' σ)
    (front₁ : ∀ z∈frontier A₁,diskExtension q (τ z)=diskExtension q z)
    (στ : ∀ z∈A₁,σ (τ z)=z) (img : τ '' A₁=A₂)
    (null₁ : volume (frontier A₁)=0) (null₂ : volume (frontier A₂)=0)
    {b : ℂ} {r : ℝ} (hbr : ‖b‖+r<1) (hsub : A₁⊆ball b r) :
    riemannianArea g (diskExtension q) (A₁\closure A₂)=0 := by
  have hu := diskExtension_riemannian_lipschitz g hqLip
  have hfin : IsFiniteMeasure (volume.restrict (closedBall b r)) :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall b r).measure_lt_top.ne
  obtain ⟨wLip,harea⟩ := sheetCollapse_area g hu o₁ o₂ nest hτ hσ front₁ στ img null₁ null₂
    measurableSet_closedBall (hsub.trans ball_subset_closedBall)
  have hmin := hq.area_closedBall_le_of_eqOn_sphere hqLip hbr
    (v := sheetCollapse (diskExtension q) A₁ τ) (fun z _ z' _ => wLip z z') (fun z hz => by
      have hz₁ : z∉A₁ := fun h => (ne_of_lt (mem_ball.mp (hsub h))) (mem_sphere.mp hz)
      simp [sheetCollapse,hz₁])
  rw [harea] at hmin
  have hnn := riemannianArea_nonneg g (diskExtension q) (A₁\closure A₂)
  linarith

end Exchange

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.riemannian_unit_interval_bound
#print axioms TwoAxisHelicoid.riemannian_lipschitz_of_closed_cover
#print axioms TwoAxisHelicoid.sheetExchange_lipschitz
#print axioms TwoAxisHelicoid.riemannianArea_split_regions
#print axioms TwoAxisHelicoid.sheetExchange_area
#print axioms TwoAxisHelicoid.IsMorreyDisk.sheetExchange_area_le
#print axioms TwoAxisHelicoid.sheetCollapse_area
#print axioms TwoAxisHelicoid.IsMorreyDisk.sheetCollapse_annulus_area_eq_zero
