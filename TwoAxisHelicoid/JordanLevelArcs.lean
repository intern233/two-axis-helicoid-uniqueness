import TwoAxisHelicoid.SimplyConnectedScalarSeparation
import TwoAxisHelicoid.FilledPlaneNeighborhood
import TwoAxisHelicoid.ProvedPlanarSchoenflies
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# A level set joining two boundary arcs of a closed disk

Topological core of Colding–Minicozzi I, Proposition I.0.16, Step 1
(`external-search/colding-minicozzi-off-axis.txt`, l. 548–560: "a curve
`σ ⊂ ∂B₅₀ₕ(z) ∩ Σ₊⁻` connects `S₁` to `S₂` and so `σ ∖ B₈ₕ(z_b) ≠ ∅`"), and of the
same step in Lemma I.0.11 (l. 466–474).  CM obtain the curve from transverse level
curves and an intersection parity.  Here it comes from the sign pattern of `f - ρ`
along the boundary loop.  No regular value, transversality or parity count is
used.

* `jordan_level_separator`: in a normal, simply connected, locally path connected
  space, connected sets `P ⊆ {f < ρ}` and `Q ⊆ {f > ρ}` are separated by a closed
  preconnected `K ⊆ {f = ρ}`.  `K` meets every preconnected set that meets
  `closure P` and `closure Q`.  It is the frontier of the filled component of
  `{f < ρ}` containing `P`, and it is connected by `simply_connected_open_frontier`.
* `jordan_level_joins_two_sets`, `jordan_level_loop_joins_arcs`: the two-arc forms.
* `jordan_level_disk_joins_two_sets`, `jordan_level_disk_loop_joins_arcs`: the same
  on a closed topological disk `D` of any space, given by `closedBall 0 1 ≃ₜ D`.
* `jordan_level_disk_loop_leaves`: the form used in Step 1.  The level piece meets
  two distinct components of an open set `O` (in CM, `B₈ₕ(z_b) ∩ Σ`), so it is not
  contained in `O`.
* `jordan_level_filled_loop_joins_arcs`, `jordan_level_filled_loop_leaves`: the same for a
  loop that need not be simple, in any copy of the plane.  The disk bounded by the loop is
  replaced by a compact filled neighbourhood `D` of the loop with `frontier D` inside any
  prescribed open neighbourhood of the loop.
* `jordan_level_domain_disk`, `jordan_level_curve_domain`: through
  `proved_planar_schoenflies`, a Jordan curve bounds a bounded domain, and the closure of
  such a domain is homeomorphic to `closedBall 0 1`.  `jordan_level_domain_disk_transfer`
  and `jordan_level_plane_domain_disk` give the same in any copy of the plane, in particular
  in the parameter plane `Schoenflies.Plane`.
* `jordan_domain_level_joins_arcs`: a closed planar Jordan domain.
* `jordan_level_unit_disk_joins_arcs`: the closed unit disk.
-/

set_option autoImplicit false

namespace TwoAxisHelicoid
open Set Topology Metric

/-- **Level separator.** Let `X` be normal, simply connected and locally path connected,
and let `f : X → ℝ` be continuous. A connected `P` on which `f < ρ` and a connected `Q`
on which `f > ρ` are separated by a closed preconnected subset `K` of the level set
`{f = ρ}`: every preconnected set meeting both `closure P` and `closure Q` meets `K`. -/
theorem jordan_level_separator {X : Type*} [TopologicalSpace X]
    [NormalSpace X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    {f : X → ℝ} (continuousF : Continuous f) {ρ : ℝ} {P Q : Set X}
    (connectedP : IsConnected P) (connectedQ : IsConnected Q)
    (below : ∀ x∈P, f x<ρ) (above : ∀ x∈Q, ρ<f x) :
    ∃ K : Set X, IsClosed K ∧ IsPreconnected K ∧ (∀ x∈K, f x=ρ) ∧
      ∀ C : Set X, IsPreconnected C → (C∩closure P).Nonempty →
        (C∩closure Q).Nonempty → (C∩K).Nonempty := by
  obtain ⟨p,pP⟩ := connectedP.nonempty
  obtain ⟨q,qQ⟩ := connectedQ.nonempty
  let U := {z : X | f z<ρ}
  have openU : IsOpen U := isOpen_lt continuousF continuous_const
  have pU : p∈U := below p pP
  let A := connectedComponentIn U p
  have openA : IsOpen A := openU.connectedComponentIn
  have AU : A⊆U := connectedComponentIn_subset U p
  have PA : P⊆A :=
    connectedP.isPreconnected.subset_connectedComponentIn pP (fun z hz => below z hz)
  have QA : Q⊆Aᶜ := fun z hz member =>
    lt_asymm (show f z<ρ from AU member) (above z hz)
  have qA : q∉A := QA qQ
  let W := fillAwayFrom q A
  have openW : IsOpen W := isOpen_fillAwayFrom openA
  have connectedW : IsConnected W := fillAwayFrom_isConnected qA openA
    (isConnected_connectedComponentIn_iff.mpr pU) (fun _ _ => openW.connectedComponentIn)
  have complementEq : Wᶜ=connectedComponentIn Aᶜ q := by
    simp only [W,fillAwayFrom,compl_compl]
  have complement : IsPreconnected Wᶜ := by
    rw [complementEq]
    exact isPreconnected_connectedComponentIn
  have connectedK := simply_connected_open_frontier openW connectedW.isPreconnected complement
  have level : ∀ z∈frontier W, f z=ρ := by
    intro z hz
    have inFrontier := frontier_open_component_subset openU p
      (frontier_fillAwayFrom_subset openA q hz)
    have closureSub : closure U⊆{w | f w≤ρ} := closure_minimal
      (fun w hw => (show f w<ρ from hw).le) (isClosed_le continuousF continuous_const)
    have upper : f z≤ρ := closureSub inFrontier.1
    have lower : ρ≤f z := le_of_not_gt (fun smaller =>
      inFrontier.2 (openU.interior_eq.symm ▸ smaller))
    exact le_antisymm upper lower
  have closureP : closure P⊆closure W := closure_mono (PA.trans (subset_fillAwayFrom q A))
  have closureQ : closure Q⊆Wᶜ := by
    have inside : Q⊆Wᶜ := by
      rw [complementEq]
      exact connectedQ.isPreconnected.subset_connectedComponentIn qQ QA
    exact closure_minimal inside openW.isClosed_compl
  refine ⟨frontier W,isClosed_frontier,connectedK,level,?_⟩
  rintro C preconnectedC ⟨c₁,c₁C,c₁P⟩ ⟨c₂,c₂C,c₂Q⟩
  by_cases c₁W : c₁∈W
  · obtain ⟨z,zC,zK⟩ :=
      preconnected_meets_frontier preconnectedC openW c₁C c₂C c₁W (closureQ c₂Q)
    exact ⟨z,zC,zK⟩
  · exact ⟨c₁,c₁C,closureP c₁P,fun inside => c₁W (interior_subset inside)⟩

/-- **Level set joining two sets.** With `P ⊆ {f < ρ}` and `Q ⊆ {f > ρ}` connected, two
preconnected sets `A₁`, `A₂`, each meeting `closure P` and `closure Q`, are joined by a
closed connected subset of the level set `{f = ρ}`. -/
theorem jordan_level_joins_two_sets {X : Type*} [TopologicalSpace X]
    [NormalSpace X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    {f : X → ℝ} (continuousF : Continuous f) {ρ : ℝ} {P Q A₁ A₂ : Set X}
    (connectedP : IsConnected P) (connectedQ : IsConnected Q)
    (below : ∀ x∈P, f x<ρ) (above : ∀ x∈Q, ρ<f x)
    (arc₁ : IsPreconnected A₁) (arc₂ : IsPreconnected A₂)
    (P₁ : (A₁∩closure P).Nonempty) (Q₁ : (A₁∩closure Q).Nonempty)
    (P₂ : (A₂∩closure P).Nonempty) (Q₂ : (A₂∩closure Q).Nonempty) :
    ∃ K : Set X, IsClosed K ∧ IsConnected K ∧ (∀ x∈K, f x=ρ) ∧
      (K∩A₁).Nonempty ∧ (K∩A₂).Nonempty := by
  obtain ⟨K,closedK,preconnectedK,level,meets⟩ :=
    jordan_level_separator continuousF connectedP connectedQ below above
  have meet₁ : (K∩A₁).Nonempty := by
    rw [inter_comm]
    exact meets A₁ arc₁ P₁ Q₁
  have meet₂ : (K∩A₂).Nonempty := by
    rw [inter_comm]
    exact meets A₂ arc₂ P₂ Q₂
  exact ⟨K,closedK,⟨meet₁.mono inter_subset_left,preconnectedK⟩,level,meet₁,meet₂⟩

/-- The four pieces of a closed loop `ℓ` cut at `t₀ ≤ t₁ < t₂ ≤ t₃ < t₄`, with
`ℓ t₄ = ℓ t₀`: the open pieces `ℓ (t₁,t₂)`, `ℓ (t₃,t₄)` are connected, the closed pieces
`ℓ [t₀,t₁]`, `ℓ [t₂,t₃]` are preconnected, and each closed piece meets the closure of
each open piece at a common endpoint. -/
theorem jordan_level_loop_meets {Y : Type*} [TopologicalSpace Y] {ℓ : ℝ → Y}
    (continuousℓ : Continuous ℓ) {t₀ t₁ t₂ t₃ t₄ : ℝ} (h₀₁ : t₀≤t₁) (h₁₂ : t₁<t₂)
    (h₂₃ : t₂≤t₃) (h₃₄ : t₃<t₄) (closes : ℓ t₄=ℓ t₀) :
    IsConnected (ℓ '' Ioo t₁ t₂) ∧ IsConnected (ℓ '' Ioo t₃ t₄) ∧
      IsPreconnected (ℓ '' Icc t₀ t₁) ∧ IsPreconnected (ℓ '' Icc t₂ t₃) ∧
      (ℓ '' Icc t₀ t₁∩closure (ℓ '' Ioo t₁ t₂)).Nonempty ∧
      (ℓ '' Icc t₀ t₁∩closure (ℓ '' Ioo t₃ t₄)).Nonempty ∧
      (ℓ '' Icc t₂ t₃∩closure (ℓ '' Ioo t₁ t₂)).Nonempty ∧
      (ℓ '' Icc t₂ t₃∩closure (ℓ '' Ioo t₃ t₄)).Nonempty := by
  have endpoint {a b s : ℝ} (lt : a<b) (hs : s∈Icc a b) : ℓ s∈closure (ℓ '' Ioo a b) := by
    apply image_closure_subset_closure_image continuousℓ
    refine ⟨s,?_,rfl⟩
    rw [closure_Ioo lt.ne]
    exact hs
  have last : ℓ t₀∈closure (ℓ '' Ioo t₃ t₄) := by
    rw [← closes]
    exact endpoint h₃₄ ⟨h₃₄.le,le_rfl⟩
  exact ⟨(isConnected_Ioo h₁₂).image _ continuousℓ.continuousOn,
    (isConnected_Ioo h₃₄).image _ continuousℓ.continuousOn,
    isPreconnected_Icc.image _ continuousℓ.continuousOn,
    isPreconnected_Icc.image _ continuousℓ.continuousOn,
    ⟨ℓ t₁,⟨t₁,⟨h₀₁,le_rfl⟩,rfl⟩,endpoint h₁₂ ⟨le_rfl,h₁₂.le⟩⟩,
    ⟨ℓ t₀,⟨t₀,⟨le_rfl,h₀₁⟩,rfl⟩,last⟩,
    ⟨ℓ t₂,⟨t₂,⟨le_rfl,h₂₃⟩,rfl⟩,endpoint h₁₂ ⟨h₁₂.le,le_rfl⟩⟩,
    ⟨ℓ t₃,⟨t₃,⟨h₂₃,le_rfl⟩,rfl⟩,endpoint h₃₄ ⟨le_rfl,h₃₄.le⟩⟩⟩

/-- **Loop form.** A closed loop `ℓ` (with `ℓ t₄ = ℓ t₀`) is cut into the arcs
`ℓ [t₀,t₁]`, `ℓ (t₁,t₂)`, `ℓ [t₂,t₃]`, `ℓ (t₃,t₄)`. Suppose `f < ρ` on the second and
`f > ρ` on the fourth. Then a closed connected piece of `{f = ρ}` meets the first and the
third arc. The loop need not be simple, and need not lie on the boundary. -/
theorem jordan_level_loop_joins_arcs {X : Type*} [TopologicalSpace X]
    [NormalSpace X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    {f : X → ℝ} (continuousF : Continuous f) {ρ : ℝ} {ℓ : ℝ → X} (continuousℓ : Continuous ℓ)
    {t₀ t₁ t₂ t₃ t₄ : ℝ} (h₀₁ : t₀≤t₁) (h₁₂ : t₁<t₂) (h₂₃ : t₂≤t₃) (h₃₄ : t₃<t₄)
    (closes : ℓ t₄=ℓ t₀) (below : ∀ t∈Ioo t₁ t₂, f (ℓ t)<ρ)
    (above : ∀ t∈Ioo t₃ t₄, ρ<f (ℓ t)) :
    ∃ K : Set X, IsClosed K ∧ IsConnected K ∧ (∀ x∈K, f x=ρ) ∧
      (K∩ℓ '' Icc t₀ t₁).Nonempty ∧ (K∩ℓ '' Icc t₂ t₃).Nonempty := by
  obtain ⟨cP,cQ,a₁,a₂,p₁,q₁,p₂,q₂⟩ :=
    jordan_level_loop_meets continuousℓ h₀₁ h₁₂ h₂₃ h₃₄ closes
  exact jordan_level_joins_two_sets continuousF cP cQ
    (by rintro _ ⟨t,ht,rfl⟩; exact below t ht) (by rintro _ ⟨t,ht,rfl⟩; exact above t ht)
    a₁ a₂ p₁ q₁ p₂ q₂

/-- **Closed topological disks.** The two-set form on a subset `D` of an arbitrary space
that is homeomorphic to the closed unit disk, for `f` continuous on `D`. The level piece
is compact. -/
theorem jordan_level_disk_joins_two_sets {Z : Type*} [TopologicalSpace Z] {D : Set Z}
    (e : closedBall (0:ℂ) 1 ≃ₜ D) {f : Z → ℝ} (continuousF : ContinuousOn f D) {ρ : ℝ}
    {P Q A₁ A₂ : Set Z} (PD : P⊆D) (QD : Q⊆D) (AD₁ : A₁⊆D) (AD₂ : A₂⊆D)
    (connectedP : IsConnected P) (connectedQ : IsConnected Q)
    (below : ∀ x∈P, f x<ρ) (above : ∀ x∈Q, ρ<f x)
    (arc₁ : IsPreconnected A₁) (arc₂ : IsPreconnected A₂)
    (P₁ : (A₁∩closure P).Nonempty) (Q₁ : (A₁∩closure Q).Nonempty)
    (P₂ : (A₂∩closure P).Nonempty) (Q₂ : (A₂∩closure Q).Nonempty) :
    ∃ K⊆D, IsCompact K ∧ IsConnected K ∧ (∀ x∈K, f x=ρ) ∧
      (K∩A₁).Nonempty ∧ (K∩A₂).Nonempty := by
  have : ContractibleSpace (closedBall (0:ℂ) 1) :=
    (convex_closedBall (0:ℂ) 1).contractibleSpace ⟨0,mem_closedBall_self zero_le_one⟩
  have : LocallyPathConnectedSpace (closedBall (0:ℂ) 1) :=
    (convex_closedBall (0:ℂ) 1).locallyPathConnectedSpace
  have : CompactSpace (closedBall (0:ℂ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  let g : closedBall (0:ℂ) 1 → Z := fun x => (e x : Z)
  have embedding : IsEmbedding g := IsEmbedding.subtypeVal.comp e.isEmbedding
  have rangeG : range g=D := by
    ext z
    constructor
    · rintro ⟨x,rfl⟩
      exact (e x).2
    · intro hz
      exact ⟨e.symm ⟨z,hz⟩,by simp only [g,Homeomorph.apply_symm_apply]⟩
  have intoRange {S : Set Z} (SD : S⊆D) : S⊆range g := fun z hz => by
    rw [rangeG]
    exact SD hz
  have imageG {S : Set Z} (SD : S⊆D) : g '' (g⁻¹' S)=S :=
    image_preimage_eq_of_subset (intoRange SD)
  have pullPre {S : Set Z} (SD : S⊆D) (hS : IsPreconnected S) : IsPreconnected (g⁻¹' S) := by
    rw [← embedding.isInducing.isPreconnected_image,imageG SD]
    exact hS
  have pullCon {S : Set Z} (SD : S⊆D) (hS : IsConnected S) : IsConnected (g⁻¹' S) := by
    refine ⟨?_,pullPre SD hS.isPreconnected⟩
    obtain ⟨z,hz⟩ := hS.nonempty
    obtain ⟨x,rfl⟩ : z∈range g := intoRange SD hz
    exact ⟨x,hz⟩
  have pullMeet {A S : Set Z} (AD : A⊆D) (SD : S⊆D) (meet : (A∩closure S).Nonempty) :
      (g⁻¹' A∩closure (g⁻¹' S)).Nonempty := by
    obtain ⟨z,zA,zS⟩ := meet
    obtain ⟨x,rfl⟩ : z∈range g := intoRange AD zA
    refine ⟨x,zA,?_⟩
    rw [embedding.closure_eq_preimage_closure_image,imageG SD]
    exact zS
  have continuousFG : Continuous (f ∘ g) :=
    continuousF.comp_continuous embedding.continuous (fun x => (e x).2)
  obtain ⟨K,closedK,connectedK,level,meet₁,meet₂⟩ := jordan_level_joins_two_sets continuousFG
    (pullCon PD connectedP) (pullCon QD connectedQ)
    (fun x hx => below (g x) hx) (fun x hx => above (g x) hx)
    (pullPre AD₁ arc₁) (pullPre AD₂ arc₂)
    (pullMeet AD₁ PD P₁) (pullMeet AD₁ QD Q₁) (pullMeet AD₂ PD P₂) (pullMeet AD₂ QD Q₂)
  refine ⟨g '' K,?_,closedK.isCompact.image embedding.continuous,
    connectedK.image _ embedding.continuous.continuousOn,?_,?_,?_⟩
  · rintro _ ⟨x,_,rfl⟩
    exact (e x).2
  · rintro _ ⟨x,hx,rfl⟩
    exact level x hx
  · obtain ⟨x,xK,xA⟩ := meet₁
    exact ⟨g x,mem_image_of_mem g xK,xA⟩
  · obtain ⟨x,xK,xA⟩ := meet₂
    exact ⟨g x,mem_image_of_mem g xK,xA⟩

/-- **Loop form on a closed topological disk.** -/
theorem jordan_level_disk_loop_joins_arcs {Z : Type*} [TopologicalSpace Z] {D : Set Z}
    (e : closedBall (0:ℂ) 1 ≃ₜ D) {f : Z → ℝ} (continuousF : ContinuousOn f D) {ρ : ℝ}
    {ℓ : ℝ → Z} (continuousℓ : Continuous ℓ) (onD : ∀ t, ℓ t∈D)
    {t₀ t₁ t₂ t₃ t₄ : ℝ} (h₀₁ : t₀≤t₁) (h₁₂ : t₁<t₂) (h₂₃ : t₂≤t₃) (h₃₄ : t₃<t₄)
    (closes : ℓ t₄=ℓ t₀) (below : ∀ t∈Ioo t₁ t₂, f (ℓ t)<ρ)
    (above : ∀ t∈Ioo t₃ t₄, ρ<f (ℓ t)) :
    ∃ K⊆D, IsCompact K ∧ IsConnected K ∧ (∀ z∈K, f z=ρ) ∧
      (K∩ℓ '' Icc t₀ t₁).Nonempty ∧ (K∩ℓ '' Icc t₂ t₃).Nonempty := by
  have sub (S : Set ℝ) : ℓ '' S⊆D := by
    rintro _ ⟨t,_,rfl⟩
    exact onD t
  obtain ⟨cP,cQ,a₁,a₂,p₁,q₁,p₂,q₂⟩ :=
    jordan_level_loop_meets continuousℓ h₀₁ h₁₂ h₂₃ h₃₄ closes
  exact jordan_level_disk_joins_two_sets e continuousF (sub _) (sub _) (sub _) (sub _) cP cQ
    (by rintro _ ⟨t,ht,rfl⟩; exact below t ht) (by rintro _ ⟨t,ht,rfl⟩; exact above t ht)
    a₁ a₂ p₁ q₁ p₂ q₂

/-- A preconnected set meeting two distinct components of `O` is not contained in `O`. -/
theorem jordan_level_not_subset_open {Z : Type*} [TopologicalSpace Z] {K O : Set Z}
    {x₁ x₂ : Z} (preconnectedK : IsPreconnected K)
    (distinct : connectedComponentIn O x₁≠connectedComponentIn O x₂)
    (meet₁ : (K∩connectedComponentIn O x₁).Nonempty)
    (meet₂ : (K∩connectedComponentIn O x₂).Nonempty) : ¬K⊆O := by
  intro inside
  obtain ⟨y₁,yK₁,yC₁⟩ := meet₁
  obtain ⟨y₂,yK₂,yC₂⟩ := meet₂
  have joined := preconnectedK.subset_connectedComponentIn yK₁ inside yK₂
  exact distinct ((connectedComponentIn_eq yC₁).trans
    ((connectedComponentIn_eq joined).trans (connectedComponentIn_eq yC₂).symm))

/-- **CM I, Proposition I.0.16, Step 1 (topological form).**
`D` is the sub-disk (`Σ₊⁻`) and `ℓ` its boundary loop. The arc `ℓ [t₀,t₁]` is the part
of `ν₁`, the arc `ℓ (t₁,t₂)` the part where `f < ρ` (`γ₃⋆`), the arc `ℓ [t₂,t₃]` the part of
`ν₂`, and the arc `ℓ (t₃,t₄)` the part where `f > ρ` (`η₊⁻`). `f` is the distance to `z`,
`O` is `B₈ₕ(z_b) ∩ Σ`, and its components through `x₁ = z₁` and `x₂ = z₂` are `S₁ ≠ S₂`.
The hypotheses `first`, `second` say that the level points of the two `ν`-arcs lie in
`S₁` and `S₂`; this is what almost monotonicity provides (see
`catenoid_monotone_param_component`). Conclusion: a compact connected piece of
`{f = ρ} ∩ D` meets `S₁` and `S₂`, hence is not contained in `O`.

With CM's data take `ρ = 51h`, not CM's `50h`. Then `below` holds because
`γ₃⋆ ⊂ B₃₀ₕ(z) ∪ Tₕ(γ_{q,z_b}) ⊂ B₅₁ₕ(z)`, and `above` holds because `η₊⁻ ⊂ H` is at
distance `> 59h` from `z`. The level points of `νᵢ ⊂ Tₕ(γ_{z_b,z₀} ∪ γ_{z₀,y_b})` lie within
`√2 h` of `z_b`, so within `2h` of `zᵢ`. At `ρ = 50h` the sign condition on `γ₃⋆` can fail
near `z_b`; that is where CM need their parity count. -/
theorem jordan_level_disk_loop_leaves {Z : Type*} [TopologicalSpace Z] {D : Set Z}
    (e : closedBall (0:ℂ) 1 ≃ₜ D) {f : Z → ℝ} (continuousF : ContinuousOn f D) {ρ : ℝ}
    {ℓ : ℝ → Z} (continuousℓ : Continuous ℓ) (onD : ∀ t, ℓ t∈D)
    {t₀ t₁ t₂ t₃ t₄ : ℝ} (h₀₁ : t₀≤t₁) (h₁₂ : t₁<t₂) (h₂₃ : t₂≤t₃) (h₃₄ : t₃<t₄)
    (closes : ℓ t₄=ℓ t₀) (below : ∀ t∈Ioo t₁ t₂, f (ℓ t)<ρ)
    (above : ∀ t∈Ioo t₃ t₄, ρ<f (ℓ t)) {O : Set Z} {x₁ x₂ : Z}
    (distinct : connectedComponentIn O x₁≠connectedComponentIn O x₂)
    (first : ∀ t∈Icc t₀ t₁, f (ℓ t)=ρ → ℓ t∈connectedComponentIn O x₁)
    (second : ∀ t∈Icc t₂ t₃, f (ℓ t)=ρ → ℓ t∈connectedComponentIn O x₂) :
    ∃ K⊆D, IsCompact K ∧ IsConnected K ∧ (∀ z∈K, f z=ρ) ∧
      (K∩connectedComponentIn O x₁).Nonempty ∧ (K∩connectedComponentIn O x₂).Nonempty ∧
      ¬K⊆O := by
  obtain ⟨K,KD,compactK,connectedK,level,⟨_,zK₁,t,ht,rfl⟩,⟨_,zK₂,s,hs,rfl⟩⟩ :=
    jordan_level_disk_loop_joins_arcs e continuousF continuousℓ onD h₀₁ h₁₂ h₂₃ h₃₄ closes
      below above
  have meet₁ : (K∩connectedComponentIn O x₁).Nonempty :=
    ⟨ℓ t,zK₁,first t ht (level _ zK₁)⟩
  have meet₂ : (K∩connectedComponentIn O x₂).Nonempty :=
    ⟨ℓ s,zK₂,second s hs (level _ zK₂)⟩
  exact ⟨K,KD,compactK,connectedK,level,meet₁,meet₂,
    jordan_level_not_subset_open connectedK.isPreconnected distinct meet₁ meet₂⟩

/-- **Loops that need not be simple.** In a copy `Z` of the plane, take a loop
`ℓ : [t₀,t₄] → U`, `U` open, with the sign pattern of `jordan_level_loop_joins_arcs`, and `f`
continuous. There is a compact `D ⊇ ℓ [t₀,t₄]` with `frontier D ⊆ U` (a filled neighbourhood of
the loop, `compact_connected_filled_plane_neighborhood`). A connected piece of `{f = ρ}` in `D`
meets `ℓ [t₀,t₁]` and `ℓ [t₂,t₃]`. This version replaces "the loop bounds a disk" and does not
need CM's "removing any loops" step. -/
theorem jordan_level_filled_loop_joins_arcs {Z : Type*} [TopologicalSpace Z] (Φ : ℂ ≃ₜ Z)
    {f : Z → ℝ} (continuousF : Continuous f) {ρ : ℝ} {ℓ : ℝ → Z} (continuousℓ : Continuous ℓ)
    {t₀ t₁ t₂ t₃ t₄ : ℝ} (h₀₁ : t₀≤t₁) (h₁₂ : t₁<t₂) (h₂₃ : t₂≤t₃) (h₃₄ : t₃<t₄)
    (closes : ℓ t₄=ℓ t₀) (below : ∀ t∈Ioo t₁ t₂, f (ℓ t)<ρ)
    (above : ∀ t∈Ioo t₃ t₄, ρ<f (ℓ t)) {U : Set Z} (openU : IsOpen U)
    (loopU : ∀ t∈Icc t₀ t₄, ℓ t∈U) :
    ∃ D : Set Z, IsCompact D ∧ frontier D⊆U ∧ ℓ '' Icc t₀ t₄⊆D ∧
      ∃ K⊆D, IsConnected K ∧ (∀ z∈K, f z=ρ) ∧
        (K∩ℓ '' Icc t₀ t₁).Nonempty ∧ (K∩ℓ '' Icc t₂ t₃).Nonempty := by
  have h04 : t₀≤t₄ := by linarith
  let L : Set ℂ := Φ.symm '' (ℓ '' Icc t₀ t₄)
  have compactL : IsCompact L := (isCompact_Icc.image continuousℓ).image Φ.symm.continuous
  have connectedL : IsConnected L := ((isConnected_Icc h04).image _
    continuousℓ.continuousOn).image _ Φ.symm.continuous.continuousOn
  have LU : L⊆Φ⁻¹' U := by
    rintro _ ⟨_,⟨t,ht,rfl⟩,rfl⟩
    show Φ (Φ.symm (ℓ t))∈U
    rw [Φ.apply_symm_apply]
    exact loopU t ht
  obtain ⟨F,openF,_,compactF,LF,boundaryF,simplyF⟩ :=
    compact_connected_filled_plane_neighborhood compactL connectedL
      (openU.preimage Φ.continuous) LU
  have : SimplyConnectedSpace F := simplyF
  have : LocallyPathConnectedSpace F := openF.locallyPathConnectedSpace
  have inF (t : ℝ) : Φ.symm (ℓ (projIcc t₀ t₄ h04 t))∈F :=
    LF ⟨_,⟨_,(projIcc t₀ t₄ h04 t).2,rfl⟩,rfl⟩
  let ℓ' : ℝ → F := fun t => ⟨Φ.symm (ℓ (projIcc t₀ t₄ h04 t)),inF t⟩
  have continuousℓ' : Continuous ℓ' := (Φ.symm.continuous.comp (continuousℓ.comp
    (continuous_subtype_val.comp continuous_projIcc))).subtype_mk _
  have agree : ∀ t∈Icc t₀ t₄, Φ (ℓ' t : ℂ)=ℓ t := by
    intro t ht
    simp only [ℓ',Φ.apply_symm_apply,projIcc_of_mem h04 ht]
  let g : F → ℝ := fun x => f (Φ x)
  have continuousG : Continuous g := continuousF.comp (Φ.continuous.comp continuous_subtype_val)
  have value (t : ℝ) (lo : t₀≤t) (hi : t≤t₄) : g (ℓ' t)=f (ℓ t) := by
    show f (Φ (ℓ' t : ℂ))=f (ℓ t)
    rw [agree t ⟨lo,hi⟩]
  have closes' : ℓ' t₄=ℓ' t₀ := by
    apply Subtype.ext
    show Φ.symm (ℓ (projIcc t₀ t₄ h04 t₄))=Φ.symm (ℓ (projIcc t₀ t₄ h04 t₀))
    rw [projIcc_right,projIcc_left]
    exact congrArg Φ.symm closes
  obtain ⟨K,_,connectedK,level,⟨_,xK₁,t,ht,rfl⟩,⟨_,xK₂,s,hs,rfl⟩⟩ :=
    jordan_level_loop_joins_arcs continuousG continuousℓ' h₀₁ h₁₂ h₂₃ h₃₄ closes'
      (fun t ht => by
        rw [value t (by linarith [ht.1]) (by linarith [ht.2])]
        exact below t ht)
      (fun t ht => by
        rw [value t (by linarith [ht.1]) ht.2.le]
        exact above t ht)
  have t₄t : t∈Icc t₀ t₄ := ⟨ht.1,ht.2.trans (by linarith)⟩
  have t₄s : s∈Icc t₀ t₄ := ⟨by linarith [hs.1],hs.2.trans h₃₄.le⟩
  refine ⟨Φ '' closure F,compactF.image Φ.continuous,?_,?_,(fun x : F => Φ x) '' K,?_,
    connectedK.image _ (Φ.continuous.comp continuous_subtype_val).continuousOn,?_,
    ⟨ℓ t,⟨ℓ' t,xK₁,agree t t₄t⟩,⟨t,ht,rfl⟩⟩,⟨ℓ s,⟨ℓ' s,xK₂,agree s t₄s⟩,⟨s,hs,rfl⟩⟩⟩
  · rw [← Φ.image_frontier]
    rintro _ ⟨x,hx,rfl⟩
    exact boundaryF (frontier_closure_subset hx)
  · rintro _ ⟨u,hu,rfl⟩
    exact ⟨Φ.symm (ℓ u),subset_closure (LF ⟨ℓ u,⟨u,hu,rfl⟩,rfl⟩),Φ.apply_symm_apply _⟩
  · rintro _ ⟨x,_,rfl⟩
    exact ⟨x.1,subset_closure x.2,rfl⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact level x hx

/-- **CM I, Proposition I.0.16, Step 1, for loops that need not be simple.** This is
`jordan_level_disk_loop_leaves` with the filled neighbourhood `D` of
`jordan_level_filled_loop_joins_arcs` in place of the disk bounded by the loop. -/
theorem jordan_level_filled_loop_leaves {Z : Type*} [TopologicalSpace Z] (Φ : ℂ ≃ₜ Z)
    {f : Z → ℝ} (continuousF : Continuous f) {ρ : ℝ} {ℓ : ℝ → Z} (continuousℓ : Continuous ℓ)
    {t₀ t₁ t₂ t₃ t₄ : ℝ} (h₀₁ : t₀≤t₁) (h₁₂ : t₁<t₂) (h₂₃ : t₂≤t₃) (h₃₄ : t₃<t₄)
    (closes : ℓ t₄=ℓ t₀) (below : ∀ t∈Ioo t₁ t₂, f (ℓ t)<ρ)
    (above : ∀ t∈Ioo t₃ t₄, ρ<f (ℓ t)) {U : Set Z} (openU : IsOpen U)
    (loopU : ∀ t∈Icc t₀ t₄, ℓ t∈U) {O : Set Z} {x₁ x₂ : Z}
    (distinct : connectedComponentIn O x₁≠connectedComponentIn O x₂)
    (first : ∀ t∈Icc t₀ t₁, f (ℓ t)=ρ → ℓ t∈connectedComponentIn O x₁)
    (second : ∀ t∈Icc t₂ t₃, f (ℓ t)=ρ → ℓ t∈connectedComponentIn O x₂) :
    ∃ D : Set Z, IsCompact D ∧ frontier D⊆U ∧ ℓ '' Icc t₀ t₄⊆D ∧
      ∃ K⊆D, IsConnected K ∧ (∀ z∈K, f z=ρ) ∧ (K∩connectedComponentIn O x₁).Nonempty ∧
        (K∩connectedComponentIn O x₂).Nonempty ∧ ¬K⊆O := by
  obtain ⟨D,compactD,frontierD,loopD,K,KD,connectedK,level,⟨_,zK₁,t,ht,rfl⟩,
      ⟨_,zK₂,s,hs,rfl⟩⟩ := jordan_level_filled_loop_joins_arcs Φ continuousF continuousℓ
    h₀₁ h₁₂ h₂₃ h₃₄ closes below above openU loopU
  have meet₁ : (K∩connectedComponentIn O x₁).Nonempty :=
    ⟨ℓ t,zK₁,first t ht (level _ zK₁)⟩
  have meet₂ : (K∩connectedComponentIn O x₂).Nonempty :=
    ⟨ℓ s,zK₂,second s hs (level _ zK₂)⟩
  exact ⟨D,compactD,frontierD,loopD,K,KD,connectedK,level,meet₁,meet₂,
    jordan_level_not_subset_open connectedK.isPreconnected distinct meet₁ meet₂⟩

/-- **Closed Jordan domains are closed disks.** A bounded open planar set whose frontier is
a Jordan curve has closure homeomorphic to the closed unit disk
(`proved_planar_schoenflies`). -/
theorem jordan_level_domain_disk {γ : sphere (0:ℂ) 1 → ℂ} (embedding : IsEmbedding γ)
    {W : Set ℂ} (openW : IsOpen W) (nonempty : W.Nonempty) (compact : IsCompact (closure W))
    (edge : frontier W=range γ) : Nonempty (closedBall (0:ℂ) 1 ≃ₜ closure W) := by
  obtain ⟨F,round⟩ := proved_planar_schoenflies γ embedding
  rw [← edge,F.image_frontier] at round
  have closed := compact.image F.continuous
  rw [F.image_closure] at closed
  have disk := bounded_domain_with_round_frontier (F.isOpenMap W openW) (nonempty.image F)
    closed round
  have filled : F '' closure W=closedBall 0 1 := by
    rw [F.image_closure,disk,closure_ball (0:ℂ) one_ne_zero]
  exact ⟨((F.isEmbedding.homeomorphImage (closure W)).trans (Homeomorph.setCongr filled)).symm⟩

/-- **A Jordan curve bounds a domain** (`proved_planar_schoenflies`): there is a bounded
open `W` whose frontier is the curve. -/
theorem jordan_level_curve_domain {γ : sphere (0:ℂ) 1 → ℂ} (embedding : IsEmbedding γ) :
    ∃ W : Set ℂ, IsOpen W ∧ W.Nonempty ∧ IsCompact (closure W) ∧ frontier W=range γ := by
  obtain ⟨F,round⟩ := proved_planar_schoenflies γ embedding
  refine ⟨F⁻¹' ball 0 1,isOpen_ball.preimage F.continuous,⟨F.symm 0,?_⟩,?_,?_⟩
  · show F (F.symm 0)∈ball (0:ℂ) 1
    rw [F.apply_symm_apply]
    exact mem_ball_self one_pos
  · rw [← F.preimage_closure,closure_ball (0:ℂ) one_ne_zero]
    exact F.isCompact_preimage.mpr (isCompact_closedBall 0 1)
  · rw [← F.preimage_frontier,frontier_ball (0:ℂ) one_ne_zero]
    calc F⁻¹' sphere (0:ℂ) 1=F⁻¹' (F '' range γ) := by rw [round]
      _=range γ := F.preimage_image _

/-- **Closed Jordan domains in a copy of the plane.** The same as `jordan_level_domain_disk`
in any space `Z` homeomorphic to `ℂ`. -/
theorem jordan_level_domain_disk_transfer {Z : Type*} [TopologicalSpace Z] (Φ : ℂ ≃ₜ Z)
    {γ : sphere (0:ℂ) 1 → Z} (embedding : IsEmbedding γ) {W : Set Z} (openW : IsOpen W)
    (nonempty : W.Nonempty) (compact : IsCompact (closure W)) (edge : frontier W=range γ) :
    Nonempty (closedBall (0:ℂ) 1 ≃ₜ closure W) := by
  have edge' : frontier (Φ⁻¹' W)=range (Φ.symm ∘ γ) := by
    rw [← Φ.preimage_frontier,edge,range_comp,Φ.image_symm]
  have compact' : IsCompact (closure (Φ⁻¹' W)) := by
    rw [← Φ.preimage_closure]
    exact Φ.isCompact_preimage.mpr compact
  obtain ⟨z,hz⟩ := nonempty
  have inside : Φ.symm z∈Φ⁻¹' W := by
    show Φ (Φ.symm z)∈W
    rw [Φ.apply_symm_apply]
    exact hz
  obtain ⟨e⟩ := jordan_level_domain_disk (Φ.symm.isEmbedding.comp embedding)
    (openW.preimage Φ.continuous) ⟨_,inside⟩ compact' edge'
  have filled : Φ '' closure (Φ⁻¹' W)=closure W := by
    rw [← Φ.preimage_closure,Φ.image_preimage]
  exact ⟨e.trans ((Φ.isEmbedding.homeomorphImage _).trans (Homeomorph.setCongr filled))⟩

/-- **Closed Jordan domains in the parameter plane** `Schoenflies.Plane` (the parameter
domain of `catenoid_segment_chain_curve`). -/
theorem jordan_level_plane_domain_disk {γ : sphere (0:ℂ) 1 → Schoenflies.Plane}
    (embedding : IsEmbedding γ) {W : Set Schoenflies.Plane} (openW : IsOpen W)
    (nonempty : W.Nonempty) (compact : IsCompact (closure W)) (edge : frontier W=range γ) :
    Nonempty (closedBall (0:ℂ) 1 ≃ₜ closure W) :=
  jordan_level_domain_disk_transfer Complex.orthonormalBasisOneI.repr.toHomeomorph embedding
    openW nonempty compact edge

/-- `complexCircleTraversal` has period one. -/
theorem jordan_level_circle_periodic (t : ℝ) :
    complexCircleTraversal (t+1)=complexCircleTraversal t := by
  apply Subtype.ext
  change circleMap 0 1 (2*Real.pi*(t+1))=circleMap 0 1 (2*Real.pi*t)
  rw [show 2*Real.pi*(t+1)=2*Real.pi*t+2*Real.pi by ring]
  exact periodic_circleMap 0 1 (2*Real.pi*t)

/-- **Level set joining two boundary arcs of a closed Jordan domain.** `W` is a bounded open
planar set whose frontier is the Jordan curve `γ`; its closure is the closed Jordan domain.
The curve is traversed by `t ↦ γ (complexCircleTraversal t)`, which has period one. The two
boundary arcs are `t ∈ [t₀,t₁]` and `t ∈ [t₂,t₃]`. Between them `f - ρ` alternates in sign:
`f < ρ` for `t ∈ (t₁,t₂)` and `f > ρ` for `t ∈ (t₃,t₀+1)`. Then a compact connected subset of
`{f = ρ}` in the closed domain meets both arcs. -/
theorem jordan_domain_level_joins_arcs {γ : sphere (0:ℂ) 1 → ℂ} (embedding : IsEmbedding γ)
    {W : Set ℂ} (openW : IsOpen W) (nonempty : W.Nonempty) (compact : IsCompact (closure W))
    (edge : frontier W=range γ) {f : ℂ → ℝ} (continuousF : ContinuousOn f (closure W))
    {ρ : ℝ} {t₀ t₁ t₂ t₃ : ℝ} (h₀₁ : t₀≤t₁) (h₁₂ : t₁<t₂) (h₂₃ : t₂≤t₃) (h₃₄ : t₃<t₀+1)
    (below : ∀ t∈Ioo t₁ t₂, f (γ (complexCircleTraversal t))<ρ)
    (above : ∀ t∈Ioo t₃ (t₀+1), ρ<f (γ (complexCircleTraversal t))) :
    ∃ K⊆closure W, IsCompact K ∧ IsConnected K ∧ (∀ z∈K, f z=ρ) ∧
      (K∩(fun t => γ (complexCircleTraversal t)) '' Icc t₀ t₁).Nonempty ∧
      (K∩(fun t => γ (complexCircleTraversal t)) '' Icc t₂ t₃).Nonempty := by
  obtain ⟨e⟩ := jordan_level_domain_disk embedding openW nonempty compact edge
  have onBoundary (t : ℝ) : γ (complexCircleTraversal t)∈closure W := by
    apply frontier_subset_closure
    rw [edge]
    exact mem_range_self _
  exact jordan_level_disk_loop_joins_arcs e continuousF
    (ℓ := fun t => γ (complexCircleTraversal t))
    (embedding.continuous.comp complexCircleTraversal_continuous) onBoundary
    h₀₁ h₁₂ h₂₃ h₃₄ (congrArg γ (jordan_level_circle_periodic t₀)) below above

/-- **The closed unit disk.** The two boundary arcs are `t ∈ [t₀,t₁]` and `t ∈ [t₂,t₃]` of
the unit circle traversed by `complexCircleTraversal`. Suppose `f < ρ` for `t ∈ (t₁,t₂)` and
`f > ρ` for `t ∈ (t₃,t₀+1)`. Then a compact connected subset of `{f = ρ}` in the closed unit
disk meets both arcs. -/
theorem jordan_level_unit_disk_joins_arcs {f : ℂ → ℝ}
    (continuousF : ContinuousOn f (closedBall 0 1)) {ρ : ℝ} {t₀ t₁ t₂ t₃ : ℝ}
    (h₀₁ : t₀≤t₁) (h₁₂ : t₁<t₂) (h₂₃ : t₂≤t₃) (h₃₄ : t₃<t₀+1)
    (below : ∀ t∈Ioo t₁ t₂, f (complexCircleTraversal t)<ρ)
    (above : ∀ t∈Ioo t₃ (t₀+1), ρ<f (complexCircleTraversal t)) :
    ∃ K⊆closedBall (0:ℂ) 1, IsCompact K ∧ IsConnected K ∧ (∀ z∈K, f z=ρ) ∧
      (K∩(fun t => (complexCircleTraversal t : ℂ)) '' Icc t₀ t₁).Nonempty ∧
      (K∩(fun t => (complexCircleTraversal t : ℂ)) '' Icc t₂ t₃).Nonempty :=
  jordan_level_disk_loop_joins_arcs (Homeomorph.refl _) continuousF
    (ℓ := fun t => (complexCircleTraversal t : ℂ))
    (continuous_subtype_val.comp complexCircleTraversal_continuous)
    (fun t => sphere_subset_closedBall (complexCircleTraversal t).2)
    h₀₁ h₁₂ h₂₃ h₃₄ (congrArg Subtype.val (jordan_level_circle_periodic t₀)) below above

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.jordan_level_separator
#print axioms TwoAxisHelicoid.jordan_level_disk_loop_leaves
#print axioms TwoAxisHelicoid.jordan_domain_level_joins_arcs
#print axioms TwoAxisHelicoid.jordan_level_unit_disk_joins_arcs
#print axioms TwoAxisHelicoid.jordan_level_filled_loop_leaves
#print axioms TwoAxisHelicoid.jordan_level_curve_domain
#print axioms TwoAxisHelicoid.jordan_level_plane_domain_disk
