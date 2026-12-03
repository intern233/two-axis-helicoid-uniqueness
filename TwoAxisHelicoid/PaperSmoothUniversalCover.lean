import Mathlib.Topology.Homotopy.Path
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Covering.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Seminorm.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-! Smooth complex-analytic universal covering space of an arbitrary connected Hausdorff
Riemann surface `M` (`ChartedSpace ℂ M`, `IsManifold 𝓘(ℂ, ℂ) ω M`).
Points are pairs `⟨x, [γ]⟩` of a base point `x : M` and a path-homotopy class `p₀ → x`.
Lifted chart balls form a topological basis, yielding `T2Space`, `PathConnectedSpace`,
`SimplyConnectedSpace`, `IsManifold 𝓘(ℂ, ℂ) ω`, `IsCoveringMap proj`, and
`IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ proj`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Complex Function CategoryTheory
open scoped Topology ContDiff Manifold unitInterval
set_option maxHeartbeats 3000000

section SmoothUniversalCover
open scoped Classical

private abbrev qmk {X : Type*} [TopologicalSpace X] {a b : X} (γ : Path a b) :
    Path.Homotopic.Quotient a b :=
  Path.Homotopic.Quotient.mk γ

private theorem qtrans_assoc {X : Type*} [TopologicalSpace X] {a b c d : X}
    (p : Path.Homotopic.Quotient a b) (q : Path.Homotopic.Quotient b c) (r : Path.Homotopic.Quotient c d) :
    (p.trans q).trans r = p.trans (q.trans r) :=
  @Category.assoc (FundamentalGroupoid X) _ ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ p q r

private theorem qtrans_refl {X : Type*} [TopologicalSpace X] {a b : X}
    (p : Path.Homotopic.Quotient a b) : p.trans (qmk (Path.refl b)) = p :=
  @Category.comp_id (FundamentalGroupoid X) _ ⟨a⟩ ⟨b⟩ p

private theorem qrefl_trans {X : Type*} [TopologicalSpace X] {a b : X}
    (p : Path.Homotopic.Quotient a b) : (qmk (Path.refl a)).trans p = p :=
  @Category.id_comp (FundamentalGroupoid X) _ ⟨a⟩ ⟨b⟩ p

private theorem qtrans_symm {X : Type*} [TopologicalSpace X] {a b : X} (γ : Path a b) :
    (qmk γ).trans (qmk γ.symm) = (qmk (Path.refl a)) :=
  @Groupoid.comp_inv (FundamentalGroupoid X) _ ⟨a⟩ ⟨b⟩ (qmk γ)

private theorem qsymm_trans {X : Type*} [TopologicalSpace X] {a b : X} (γ : Path a b) :
    (qmk γ.symm).trans (qmk γ) = (qmk (Path.refl b)) :=
  @Groupoid.inv_comp (FundamentalGroupoid X) _ ⟨a⟩ ⟨b⟩ (qmk γ)

variable (M : Type*) [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]

/-- The point set of the universal cover of `M` based at `p₀`: pairs `⟨x, [γ]⟩`. -/
def UniversalCoverSpace (p₀ : M) : Type _ :=
  Σ x : M, Path.Homotopic.Quotient p₀ x

variable {M}

/-- Projection from the universal cover down to `M`. -/
def UniversalCoverSpace.proj {p₀ : M} (u : UniversalCoverSpace M p₀) : M := u.1

/-- Canonical lift of the basepoint `p₀`. -/
def UniversalCoverSpace.base (p₀ : M) : UniversalCoverSpace M p₀ :=
  ⟨p₀, (qmk (Path.refl p₀))⟩

/-- Canonical straight-line path inside a convex chart ball `e.symm '' ball c r`. -/
def chartBallSegment (e : OpenPartialHomeomorph M ℂ) (c : ℂ) (r : ℝ)
    (hsub : ball c r ⊆ e.target) {a b : M}
    (ha : a ∈ e.symm '' ball c r) (hb : b ∈ e.symm '' ball c r) : Path a b where
  toFun t := e.symm ((1 - (t : ℝ)) • e a + (t : ℝ) • e b)
  continuous_toFun := by
    have ha_b : e a ∈ ball c r := by
      rcases ha with ⟨z, hz, rfl⟩; rwa [e.right_inv (hsub hz)]
    have hb_b : e b ∈ ball c r := by
      rcases hb with ⟨z, hz, rfl⟩; rwa [e.right_inv (hsub hz)]
    have hline : Continuous (fun t : I => (1 - (t : ℝ)) • e a + (t : ℝ) • e b) :=
      ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
        (continuous_subtype_val.smul continuous_const)
    exact e.symm.continuousOn.comp_continuous hline fun t =>
      hsub (convex_ball c r ha_b hb_b (sub_nonneg.mpr t.2.2) t.2.1 (by ring))
  source' := by
    rcases ha with ⟨z, hz, rfl⟩
    simp [e.right_inv (hsub hz)]
  target' := by
    rcases hb with ⟨z, hz, rfl⟩
    simp [e.right_inv (hsub hz)]

theorem chartBallSegment_mem (e : OpenPartialHomeomorph M ℂ) (c : ℂ) (r : ℝ)
    (hsub : ball c r ⊆ e.target) {a b : M}
    (ha : a ∈ e.symm '' ball c r) (hb : b ∈ e.symm '' ball c r) (t : I) :
    chartBallSegment e c r hsub ha hb t ∈ e.symm '' ball c r := by
  have ha_b : e a ∈ ball c r := by rcases ha with ⟨z, hz, rfl⟩; rwa [e.right_inv (hsub hz)]
  have hb_b : e b ∈ ball c r := by rcases hb with ⟨z, hz, rfl⟩; rwa [e.right_inv (hsub hz)]
  exact ⟨_, convex_ball c r ha_b hb_b (sub_nonneg.mpr t.2.2) t.2.1 (by ring), rfl⟩

/-- Any two paths with the same endpoints lying inside a chart ball `e.symm '' ball c r`
are homotopic rel endpoints. -/
theorem chartBall_paths_homotopic (e : OpenPartialHomeomorph M ℂ) (c : ℂ) (r : ℝ)
    (hsub : ball c r ⊆ e.target) {a b : M}
    (γ₁ γ₂ : Path a b)
    (h₁ : ∀ t, γ₁ t ∈ e.symm '' ball c r) (h₂ : ∀ t, γ₂ t ∈ e.symm '' ball c r) :
    Path.Homotopic γ₁ γ₂ := by
  have hmem_src : ∀ {y : M}, y ∈ e.symm '' ball c r → y ∈ e.source ∧ e y ∈ ball c r := by
    rintro y ⟨z, hz, rfl⟩
    exact ⟨e.map_target (hsub hz), by rwa [e.right_inv (hsub hz)]⟩
  have hcont₁ : Continuous (fun t : I => e (γ₁ t)) :=
    e.continuousOn.comp_continuous γ₁.continuous fun t => (hmem_src (h₁ t)).1
  have hcont₂ : Continuous (fun t : I => e (γ₂ t)) :=
    e.continuousOn.comp_continuous γ₂.continuous fun t => (hmem_src (h₂ t)).1
  refine ⟨{
    toFun := fun st => e.symm ((1 - (st.1 : ℝ)) • e (γ₁ st.2) + (st.1 : ℝ) • e (γ₂ st.2))
    continuous_toFun := by
      have hlin : Continuous (fun st : I × I => (1 - (st.1 : ℝ)) • e (γ₁ st.2) + (st.1 : ℝ) • e (γ₂ st.2)) :=
        ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul (hcont₁.comp continuous_snd)).add
          ((continuous_subtype_val.comp continuous_fst).smul (hcont₂.comp continuous_snd))
      exact e.symm.continuousOn.comp_continuous hlin fun st =>
        hsub (convex_ball c r (hmem_src (h₁ st.2)).2 (hmem_src (h₂ st.2)).2
          (sub_nonneg.mpr st.1.2.2) st.1.2.1 (by ring))
    map_zero_left := fun t => by
      simp [e.left_inv (hmem_src (h₁ t)).1]
    map_one_left := fun t => by
      simp [e.left_inv (hmem_src (h₂ t)).1]
    prop' := fun s t ht => by
      rcases ht with rfl | rfl
      · change e.symm ((1 - (s : ℝ)) • e (γ₁ 0) + (s : ℝ) • e (γ₂ 0)) = γ₁ 0
        rw [γ₁.source, γ₂.source, ← add_smul, sub_add_cancel, one_smul]
        have ha : a ∈ e.source := by have := (hmem_src (h₁ 0)).1; rwa [γ₁.source] at this
        exact e.left_inv ha
      · change e.symm ((1 - (s : ℝ)) • e (γ₁ 1) + (s : ℝ) • e (γ₂ 1)) = γ₁ 1
        rw [γ₁.target, γ₂.target, ← add_smul, sub_add_cancel, one_smul]
        have hb : b ∈ e.source := by have := (hmem_src (h₁ 1)).1; rwa [γ₁.target] at this
        exact e.left_inv hb
  }⟩

/-- A lifted open chart ball around a point `u` in the universal cover. -/
def universalLiftBall {p₀ : M} (u : UniversalCoverSpace M p₀)
    (e : OpenPartialHomeomorph M ℂ) (c : ℂ) (r : ℝ)
    (hsub : ball c r ⊆ e.target) (hu : u.1 ∈ e.symm '' ball c r) :
    Set (UniversalCoverSpace M p₀) :=
  { v | ∃ hv : v.1 ∈ e.symm '' ball c r,
      v.2 = u.2.trans (qmk (chartBallSegment e c r hsub hu hv)) }

theorem mem_universalLiftBall_self {p₀ : M} (u : UniversalCoverSpace M p₀)
    (e : OpenPartialHomeomorph M ℂ) (c : ℂ) (r : ℝ)
    (hsub : ball c r ⊆ e.target) (hu : u.1 ∈ e.symm '' ball c r) :
    u ∈ universalLiftBall u e c r hsub hu := by
  refine ⟨hu, ?_⟩
  have hhom : Path.Homotopic (chartBallSegment e c r hsub hu hu) (Path.refl u.1) :=
    chartBall_paths_homotopic e c r hsub _ _ (chartBallSegment_mem e c r hsub hu hu) (fun _ => hu)
  have hq : (qmk (chartBallSegment e c r hsub hu hu) : Path.Homotopic.Quotient u.1 u.1) = (qmk (Path.refl u.1)) :=
    Quotient.sound hhom
  rw [hq]
  exact (qtrans_refl u.2).symm

/-- Re-centering a lifted ball at any point inside it gives the exact same set. -/
theorem universalLiftBall_eq_of_mem {p₀ : M} {u w : UniversalCoverSpace M p₀}
    (e : OpenPartialHomeomorph M ℂ) (c : ℂ) (r : ℝ)
    (hsub : ball c r ⊆ e.target) (hu : u.1 ∈ e.symm '' ball c r)
    (hw : w ∈ universalLiftBall u e c r hsub hu) :
    universalLiftBall w e c r hsub hw.1 = universalLiftBall u e c r hsub hu := by
  have hw_ball := hw.1
  have hw_eq := hw.2
  ext v
  constructor
  · rintro ⟨hv_ball, hv_eq⟩
    refine ⟨hv_ball, ?_⟩
    rw [hv_eq, hw_eq, qtrans_assoc]
    congr 1
    apply Quotient.sound
    apply chartBall_paths_homotopic e c r hsub
    · intro t
      change (if (t : ℝ) ≤ 1 / 2 then _ else _) ∈ _
      split_ifs
      · exact chartBallSegment_mem e c r hsub hu hw_ball _
      · exact chartBallSegment_mem e c r hsub hw_ball hv_ball _
    · exact chartBallSegment_mem e c r hsub hu hv_ball
  · rintro ⟨hv_ball, hv_eq⟩
    refine ⟨hv_ball, ?_⟩
    rw [hv_eq, hw_eq, qtrans_assoc]
    congr 1
    apply Quotient.sound
    apply chartBall_paths_homotopic e c r hsub
    · exact chartBallSegment_mem e c r hsub hu hv_ball
    · intro t
      change (if (t : ℝ) ≤ 1 / 2 then _ else _) ∈ _
      split_ifs
      · exact chartBallSegment_mem e c r hsub hu hw_ball _
      · exact chartBallSegment_mem e c r hsub hw_ball hv_ball _

/-- Monotonicity: a lifted sub-ball contained inside a larger chart ball is a subset of the
larger lifted ball. -/
theorem universalLiftBall_subset {p₀ : M} {w : UniversalCoverSpace M p₀}
    (e₁ e₂ : OpenPartialHomeomorph M ℂ) (c₁ c₂ : ℂ) (r₁ r₂ : ℝ)
    (hsub₁ : ball c₁ r₁ ⊆ e₁.target) (hsub₂ : ball c₂ r₂ ⊆ e₂.target)
    (hw₁ : w.1 ∈ e₁.symm '' ball c₁ r₁) (hw₂ : w.1 ∈ e₂.symm '' ball c₂ r₂)
    (hinc : e₁.symm '' ball c₁ r₁ ⊆ e₂.symm '' ball c₂ r₂) :
    universalLiftBall w e₁ c₁ r₁ hsub₁ hw₁ ⊆ universalLiftBall w e₂ c₂ r₂ hsub₂ hw₂ := by
  rintro v ⟨hv₁, hv_eq⟩
  refine ⟨hinc hv₁, ?_⟩
  rw [hv_eq]
  congr 1
  apply Quotient.sound
  apply chartBall_paths_homotopic e₂ c₂ r₂ hsub₂
  · intro t; exact hinc (chartBallSegment_mem e₁ c₁ r₁ hsub₁ hw₁ hv₁ t)
  · exact chartBallSegment_mem e₂ c₂ r₂ hsub₂ hw₂ (hinc hv₁)

/-- For any open neighborhood `V` of `x` in `M`, there is a chart ball around `x` inside `V`. -/
theorem exists_chartBall_subset (x : M) {V : Set M} (hV : IsOpen V) (hx : x ∈ V) :
    ∃ r > 0, ∃ _ : ball (chartAt ℂ x x) r ⊆ (chartAt ℂ x).target,
      (chartAt ℂ x).symm '' ball (chartAt ℂ x x) r ⊆ V := by
  let e := chartAt ℂ x
  have hxs : x ∈ e.source := mem_chart_source ℂ x
  have hop : IsOpen (e.target ∩ e.symm ⁻¹' V) := e.isOpen_inter_preimage_symm hV
  have hmem : e x ∈ e.target ∩ e.symm ⁻¹' V := ⟨e.map_source hxs, by simpa [e.left_inv hxs] using hx⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hop (e x) hmem
  refine ⟨r, hr, fun z hz => (hball hz).1, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact (hball hz).2

/-- The collection of all lifted chart balls in `UniversalCoverSpace M p₀`. -/
def universalLiftBasis (p₀ : M) : Set (Set (UniversalCoverSpace M p₀)) :=
  { U | ∃ (u : UniversalCoverSpace M p₀) (e : OpenPartialHomeomorph M ℂ) (_ : e ∈ atlas ℂ M)
      (c : ℂ) (r : ℝ) (hsub : ball c r ⊆ e.target) (hu : u.1 ∈ e.symm '' ball c r),
      U = universalLiftBall u e c r hsub hu }

/-- The topology on `UniversalCoverSpace M p₀` generated by lifted chart balls. -/
@[instance_reducible] def UniversalCoverSpace.topology (p₀ : M) :
    TopologicalSpace (UniversalCoverSpace M p₀) :=
  TopologicalSpace.generateFrom (universalLiftBasis p₀)

theorem universalLiftBasis_isTopologicalBasis (p₀ : M) :
    letI := UniversalCoverSpace.topology p₀
    TopologicalSpace.IsTopologicalBasis (universalLiftBasis p₀) := by
  let _ := UniversalCoverSpace.topology p₀
  refine TopologicalSpace.IsTopologicalBasis.mk ?_ ?_ rfl
  · rintro _ ⟨u₁, e₁, he₁, c₁, r₁, hsub₁, hu₁, rfl⟩ _ ⟨u₂, e₂, he₂, c₂, r₂, hsub₂, hu₂, rfl⟩ w ⟨hw₁, hw₂⟩
    have hop₁ : IsOpen (e₁.symm '' ball c₁ r₁) :=
      e₁.symm.isOpen_image_of_subset_source isOpen_ball hsub₁
    have hop₂ : IsOpen (e₂.symm '' ball c₂ r₂) :=
      e₂.symm.isOpen_image_of_subset_source isOpen_ball hsub₂
    obtain ⟨ρ, hρ, hsubρ, hinc⟩ := exists_chartBall_subset w.1 (hop₁.inter hop₂) ⟨hw₁.1, hw₂.1⟩
    let ew := chartAt ℂ w.1
    have hw_self : w.1 ∈ ew.symm '' ball (ew w.1) ρ :=
      ⟨ew w.1, mem_ball_self hρ, ew.left_inv (mem_chart_source ℂ w.1)⟩
    refine ⟨universalLiftBall w ew (ew w.1) ρ hsubρ hw_self,
      ⟨w, ew, chart_mem_atlas ℂ w.1, ew w.1, ρ, hsubρ, hw_self, rfl⟩,
      mem_universalLiftBall_self w ew (ew w.1) ρ hsubρ hw_self, ?_⟩
    rw [← universalLiftBall_eq_of_mem e₁ c₁ r₁ hsub₁ hu₁ hw₁,
        ← universalLiftBall_eq_of_mem e₂ c₂ r₂ hsub₂ hu₂ hw₂]
    exact subset_inter
      (universalLiftBall_subset ew e₁ (ew w.1) c₁ ρ r₁ hsubρ hsub₁ hw_self hw₁.1 (hinc.trans inter_subset_left))
      (universalLiftBall_subset ew e₂ (ew w.1) c₂ ρ r₂ hsubρ hsub₂ hw_self hw₂.1 (hinc.trans inter_subset_right))
  · apply Set.eq_univ_of_forall
    intro u
    obtain ⟨r, hr, hsub, _⟩ := exists_chartBall_subset u.1 isOpen_univ (mem_univ u.1)
    let eu := chartAt ℂ u.1
    have hu_self : u.1 ∈ eu.symm '' ball (eu u.1) r :=
      ⟨eu u.1, mem_ball_self hr, eu.left_inv (mem_chart_source ℂ u.1)⟩
    exact mem_sUnion.mpr ⟨universalLiftBall u eu (eu u.1) r hsub hu_self,
      ⟨u, eu, chart_mem_atlas ℂ u.1, eu u.1, r, hsub, hu_self, rfl⟩,
      mem_universalLiftBall_self u eu (eu u.1) r hsub hu_self⟩

theorem universalLiftBall_isOpen {p₀ : M} (u : UniversalCoverSpace M p₀)
    (e : OpenPartialHomeomorph M ℂ) (he : e ∈ atlas ℂ M) (c : ℂ) (r : ℝ)
    (hsub : ball c r ⊆ e.target) (hu : u.1 ∈ e.symm '' ball c r) :
    letI := UniversalCoverSpace.topology p₀
    IsOpen (universalLiftBall u e c r hsub hu) := by
  let _ := UniversalCoverSpace.topology p₀
  exact (universalLiftBasis_isTopologicalBasis p₀).isOpen ⟨u, e, he, c, r, hsub, hu, rfl⟩

theorem UniversalCoverSpace.continuous_proj (p₀ : M) :
    letI := UniversalCoverSpace.topology p₀
    Continuous (UniversalCoverSpace.proj (p₀ := p₀)) := by
  let _ := UniversalCoverSpace.topology p₀
  rw [continuous_def]
  intro V hV
  rw [isOpen_iff_forall_mem_open]
  intro u hu
  obtain ⟨r, hr, hsub, hinc⟩ := exists_chartBall_subset u.1 hV hu
  let eu := chartAt ℂ u.1
  have hu_self : u.1 ∈ eu.symm '' ball (eu u.1) r :=
    ⟨eu u.1, mem_ball_self hr, eu.left_inv (mem_chart_source ℂ u.1)⟩
  refine ⟨universalLiftBall u eu (eu u.1) r hsub hu_self, fun v hv => hinc hv.1,
    universalLiftBall_isOpen u eu (chart_mem_atlas ℂ u.1) (eu u.1) r hsub hu_self,
    mem_universalLiftBall_self u eu (eu u.1) r hsub hu_self⟩

theorem UniversalCoverSpace.t2Space (p₀ : M) :
    letI := UniversalCoverSpace.topology p₀
    T2Space (UniversalCoverSpace M p₀) := by
  let _ := UniversalCoverSpace.topology p₀
  constructor
  intro u v huv
  by_cases hbase : u.1 = v.1
  · obtain ⟨r, hr, hsub, _⟩ := exists_chartBall_subset u.1 isOpen_univ (mem_univ u.1)
    let eu := chartAt ℂ u.1
    have hu_self : u.1 ∈ eu.symm '' ball (eu u.1) r :=
      ⟨eu u.1, mem_ball_self hr, eu.left_inv (mem_chart_source ℂ u.1)⟩
    have hv_self : v.1 ∈ eu.symm '' ball (eu u.1) r := hbase ▸ hu_self
    refine ⟨universalLiftBall u eu (eu u.1) r hsub hu_self,
            universalLiftBall v eu (eu u.1) r hsub hv_self,
            universalLiftBall_isOpen u eu (chart_mem_atlas ℂ u.1) (eu u.1) r hsub hu_self,
            universalLiftBall_isOpen v eu (chart_mem_atlas ℂ u.1) (eu u.1) r hsub hv_self,
            mem_universalLiftBall_self u eu (eu u.1) r hsub hu_self,
            mem_universalLiftBall_self v eu (eu u.1) r hsub hv_self, ?_⟩
    rw [Set.disjoint_left]
    intro w hwu hwv
    rcases hwu with ⟨hw_ball, hwu_eq⟩
    rcases hwv with ⟨_, hwv_eq⟩
    apply huv
    cases u with
    | mk x₁ α₁ =>
      cases v with
      | mk x₂ α₂ =>
        dsimp only at hbase
        subst hbase
        have hseg : α₁.trans (qmk (chartBallSegment eu (eu x₁) r hsub hu_self hw_ball)) =
            α₂.trans (qmk (chartBallSegment eu (eu x₁) r hsub hv_self hw_ball)) :=
          hwu_eq.symm.trans hwv_eq
        have hcancel := congrArg (fun q => q.trans (qmk ((chartBallSegment eu (eu x₁) r hsub hu_self hw_ball).symm))) hseg
        simp only [qtrans_assoc] at hcancel
        have hsymm : (qmk (chartBallSegment eu (eu x₁) r hsub hu_self hw_ball)).trans
            (qmk (chartBallSegment eu (eu x₁) r hsub hu_self hw_ball).symm) = (qmk (Path.refl x₁)) :=
          qtrans_symm _
        change α₁.trans ((qmk (chartBallSegment eu (eu x₁) r hsub hu_self hw_ball)).trans
            (qmk (chartBallSegment eu (eu x₁) r hsub hu_self hw_ball).symm)) =
          α₂.trans ((qmk (chartBallSegment eu (eu x₁) r hsub hu_self hw_ball)).trans
            (qmk (chartBallSegment eu (eu x₁) r hsub hu_self hw_ball).symm)) at hcancel
        rw [hsymm, qtrans_refl, qtrans_refl] at hcancel
        exact congrArg (Sigma.mk x₁) hcancel
  · obtain ⟨U, V, hU, hV, hu, hv, hdisj⟩ := t2_separation hbase
    exact ⟨UniversalCoverSpace.proj ⁻¹' U, UniversalCoverSpace.proj ⁻¹' V,
      hU.preimage (UniversalCoverSpace.continuous_proj p₀),
      hV.preimage (UniversalCoverSpace.continuous_proj p₀), hu, hv,
      hdisj.preimage UniversalCoverSpace.proj⟩

/-- The projection `UniversalCoverSpace M p₀ → M` is a genuine covering map. -/
theorem UniversalCoverSpace.isCoveringMap_proj (p₀ : M) :
    letI := UniversalCoverSpace.topology p₀
    IsCoveringMap (UniversalCoverSpace.proj (p₀ := p₀)) := by
  let _ := UniversalCoverSpace.topology p₀
  intro x
  obtain ⟨r, hr, hsub, _⟩ := exists_chartBall_subset x isOpen_univ (mem_univ x)
  let e := chartAt ℂ x
  let U := e.symm '' ball (e x) r
  have hU_open : IsOpen U := e.symm.isOpen_image_of_subset_source isOpen_ball hsub
  have hxU : x ∈ U := ⟨e x, mem_ball_self hr, e.left_inv (mem_chart_source ℂ x)⟩
  let F := Path.Homotopic.Quotient p₀ x
  let _ : TopologicalSpace F := ⊥
  have hdisc : DiscreteTopology F := ⟨rfl⟩
  refine @IsEvenlyCovered.to_isEvenlyCovered_preimage _ _ _ _ _ F _ x ?_
  refine ⟨hdisc, U, hxU, hU_open, hU_open.preimage (UniversalCoverSpace.continuous_proj p₀), ?_⟩
  let H : (UniversalCoverSpace.proj (p₀ := p₀) ⁻¹' U) ≃ₜ (U × F) := {
    toFun := fun v =>
      (⟨v.1.1, v.2⟩, v.1.2.trans (qmk ((chartBallSegment e (e x) r hsub hxU v.2).symm)))
    invFun := fun yα =>
      ⟨⟨yα.1.1, yα.2.trans (qmk (chartBallSegment e (e x) r hsub hxU yα.1.2))⟩, yα.1.2⟩
    left_inv := fun ⟨⟨y, β⟩, hy⟩ => by
      apply Subtype.ext
      refine Sigma.ext rfl (heq_of_eq ?_)
      have hy' : y ∈ U := hy
      change (β.trans (qmk (chartBallSegment e (e x) r hsub hxU hy').symm)).trans
          (qmk (chartBallSegment e (e x) r hsub hxU hy')) = β
      rw [qtrans_assoc]
      exact (congrArg (fun q => β.trans q) (qsymm_trans _)).trans (qtrans_refl β)
    right_inv := fun ⟨⟨y, hy⟩, α⟩ => by
      refine Prod.ext rfl ?_
      change (Path.Homotopic.Quotient.trans α (qmk (chartBallSegment e (e x) r hsub hxU hy))).trans
          (qmk (chartBallSegment e (e x) r hsub hxU hy).symm) = α
      rw [qtrans_assoc, qtrans_symm, qtrans_refl]
    continuous_toFun := by
      rw [continuous_iff_continuousAt]
      intro v
      let α : F := v.1.2.trans (qmk ((chartBallSegment e (e x) r hsub hxU v.2).symm))
      let B := universalLiftBall (⟨x, α⟩ : UniversalCoverSpace M p₀) e (e x) r hsub hxU
      have hvB : v.1 ∈ B := by
        refine ⟨v.2, ?_⟩
        have hsymm : (qmk ((chartBallSegment e (e x) r hsub hxU v.2).symm) : Path.Homotopic.Quotient v.1.1 x).trans
            (qmk (chartBallSegment e (e x) r hsub hxU v.2)) = qmk (Path.refl v.1.1) :=
          qsymm_trans _
        change v.1.2 = (v.1.2.trans (qmk (chartBallSegment e (e x) r hsub hxU v.2).symm)).trans
            (qmk (chartBallSegment e (e x) r hsub hxU v.2))
        rw [qtrans_assoc, hsymm]
        exact (qtrans_refl v.1.2).symm
      have hB_open : IsOpen B := universalLiftBall_isOpen ⟨x, α⟩ e (chart_mem_atlas ℂ x) (e x) r hsub hxU
      have hconst : ContinuousAt (fun w : (UniversalCoverSpace.proj (p₀ := p₀) ⁻¹' U) => ((⟨w.1.1, w.2⟩ : U), α)) v :=
        (((UniversalCoverSpace.continuous_proj p₀).comp continuous_subtype_val).subtype_mk _).continuousAt.prodMk
          continuousAt_const
      refine hconst.congr ?_
      filter_upwards [(hB_open.preimage continuous_subtype_val).mem_nhds hvB] with w hw
      refine Prod.ext rfl ?_
      symm
      have hw2 : w.1.1 ∈ U := w.2
      change w.1.2.trans (qmk (chartBallSegment e (e x) r hsub hxU hw2).symm) = α
      rw [hw.2, qtrans_assoc]
      exact (congrArg (fun q => α.trans q) (qtrans_symm _)).trans (qtrans_refl α)
    continuous_invFun := by
      rw [continuous_iff_continuousAt]
      rintro ⟨⟨y, hy⟩, α⟩
      rw [ContinuousAt, Filter.tendsto_def]
      intro W hW
      let u₀ : UniversalCoverSpace M p₀ := ⟨y, α.trans (qmk (chartBallSegment e (e x) r hsub hxU hy))⟩
      rw [nhds_induced] at hW
      obtain ⟨W', hW', hW'_sub⟩ := hW
      obtain ⟨B, hB_mem, hu₀B, hBW'⟩ := (universalLiftBasis_isTopologicalBasis p₀).mem_nhds_iff.mp hW'
      rcases hB_mem with ⟨u₁, e₁, he₁, c₁, r₁, hsub₁, hu₁, rfl⟩
      have hB_eq := universalLiftBall_eq_of_mem e₁ c₁ r₁ hsub₁ hu₁ hu₀B
      have hU₁_open : IsOpen (e₁.symm '' ball c₁ r₁) :=
        e₁.symm.isOpen_image_of_subset_source isOpen_ball hsub₁
      obtain ⟨ρ, hρ, hsubρ, hinc⟩ := exists_chartBall_subset y (hU_open.inter hU₁_open) ⟨hy, hu₀B.1⟩
      let ey := chartAt ℂ y
      let V := ey.symm '' ball (ey y) ρ
      have hV_open : IsOpen V := ey.symm.isOpen_image_of_subset_source isOpen_ball hsubρ
      have hyV : y ∈ V := ⟨ey y, mem_ball_self hρ, ey.left_inv (mem_chart_source ℂ y)⟩
      have hVU_open : IsOpen ((Subtype.val : U → M) ⁻¹' V) := hV_open.preimage continuous_subtype_val
      refine Filter.mem_of_superset ((hVU_open.prod (isOpen_discrete {α})).mem_nhds ⟨hyV, rfl⟩) ?_
      rintro ⟨⟨z, hzU⟩, β⟩ ⟨hzV, hβα⟩
      have hβα' : β = α := hβα
      rw [hβα']
      apply hW'_sub
      apply hBW'
      rw [← hB_eq]
      have hsub_ball := universalLiftBall_subset ey e₁ (ey y) c₁ ρ r₁ hsubρ hsub₁ hyV hu₀B.1
        (hinc.trans inter_subset_right)
      apply hsub_ball
      refine ⟨hzV, ?_⟩
      change Path.Homotopic.Quotient.trans α (qmk (chartBallSegment e (e x) r hsub hxU hzU)) =
        (Path.Homotopic.Quotient.trans α (qmk (chartBallSegment e (e x) r hsub hxU hy))).trans
          (qmk (chartBallSegment ey (ey y) ρ hsubρ hyV hzV))
      rw [qtrans_assoc]
      congr 1
      apply Quotient.sound
      apply chartBall_paths_homotopic e (e x) r hsub
      · exact chartBallSegment_mem e (e x) r hsub hxU hzU
      · intro t
        change (if (t : ℝ) ≤ 1 / 2 then _ else _) ∈ _
        split_ifs
        · exact chartBallSegment_mem e (e x) r hsub hxU hy _
        · exact (hinc (chartBallSegment_mem ey (ey y) ρ hsubρ hyV hzV _)).1
  }
  exact ⟨H, fun _ => rfl⟩

/-- Preferred lifted chart around a point `u` of `UniversalCoverSpace M p₀`. -/
private def universalChartRadius (x : M) : ℝ :=
  (exists_chartBall_subset x isOpen_univ (mem_univ x)).choose

private theorem universalChartRadius_pos (x : M) : 0 < universalChartRadius x :=
  (exists_chartBall_subset x isOpen_univ (mem_univ x)).choose_spec.1

private theorem universalChartRadius_sub (x : M) :
    ball (chartAt ℂ x x) (universalChartRadius x) ⊆ (chartAt ℂ x).target :=
  (exists_chartBall_subset x isOpen_univ (mem_univ x)).choose_spec.2.choose

private theorem universalChart_self_mem (x : M) :
    x ∈ (chartAt ℂ x).symm '' ball (chartAt ℂ x x) (universalChartRadius x) :=
  ⟨chartAt ℂ x x, mem_ball_self (universalChartRadius_pos x),
    (chartAt ℂ x).left_inv (mem_chart_source ℂ x)⟩

/-- Chart on `UniversalCoverSpace M p₀` around `u` obtained by lifting the chart ball at `u.1`. -/
def universalCoverChart {p₀ : M} (u : UniversalCoverSpace M p₀) :
    letI := UniversalCoverSpace.topology p₀
    OpenPartialHomeomorph (UniversalCoverSpace M p₀) ℂ :=
  letI := UniversalCoverSpace.topology p₀
  let e := chartAt ℂ u.1
  let r := universalChartRadius u.1
  let hsub := universalChartRadius_sub u.1
  let hu := universalChart_self_mem u.1
  { toFun := fun v => e v.1
    invFun := fun z =>
      if hz : z ∈ ball (e u.1) r then
        ⟨e.symm z, u.2.trans (qmk (chartBallSegment e (e u.1) r hsub hu ⟨z, hz, rfl⟩))⟩
      else u
    source := universalLiftBall u e (e u.1) r hsub hu
    target := ball (e u.1) r
    map_source' := fun v hv => by
      rcases hv.1 with ⟨z, hz, hze⟩
      rw [← hze, e.right_inv (hsub hz)]
      exact hz
    map_target' := fun z hz => by
      simp only [hz, ↓reduceDIte]
      exact ⟨⟨z, hz, rfl⟩, rfl⟩
    left_inv' := fun v hv => by
      have hzb : e v.1 ∈ ball (e u.1) r := by
        rcases hv.1 with ⟨z, hz, hze⟩
        rw [← hze, e.right_inv (hsub hz)]; exact hz
      have hvs : v.1 ∈ e.source := by
        rcases hv.1 with ⟨z, hz, hze⟩
        rw [← hze]; exact e.map_target (hsub hz)
      simp only [hzb, ↓reduceDIte]
      apply Sigma.ext (e.left_inv hvs)
      have haux : ∀ (y : M) (hy : y = v.1) (hyb : y ∈ e.symm '' ball (e u.1) r),
          HEq (u.2.trans (qmk (chartBallSegment e (e u.1) r hsub hu hyb))) v.2 := by
        rintro _ rfl hyb
        exact heq_of_eq hv.2.symm
      exact haux (e.symm (e v.1)) (e.left_inv hvs) ⟨e v.1, hzb, rfl⟩
    right_inv' := fun z hz => by
      simp only [hz, ↓reduceDIte]
      exact e.right_inv (hsub hz)
    open_source := universalLiftBall_isOpen u e (chart_mem_atlas ℂ u.1) (e u.1) r hsub hu
    open_target := isOpen_ball
    continuousOn_toFun := e.continuousOn.comp (UniversalCoverSpace.continuous_proj p₀).continuousOn
      (fun v hv => by rcases hv.1 with ⟨z, hz, hze⟩; rw [← hze]; exact e.map_target (hsub hz))
    continuousOn_invFun := by
      intro z hz
      rw [continuousWithinAt_iff_continuousAt (isOpen_ball.mem_nhds hz)]
      rw [ContinuousAt, Filter.tendsto_def]
      intro W hW
      let w : UniversalCoverSpace M p₀ :=
        ⟨e.symm z, u.2.trans (qmk (chartBallSegment e (e u.1) r hsub hu ⟨z, hz, rfl⟩))⟩
      have hW_w : W ∈ 𝓝 w := by simpa [hz] using hW
      obtain ⟨B, hB_mem, hwB, hBW⟩ := (universalLiftBasis_isTopologicalBasis p₀).mem_nhds_iff.mp hW_w
      rcases hB_mem with ⟨u₁, e₁, he₁, c₁, r₁, hsub₁, hu₁, rfl⟩
      have hB_eq := universalLiftBall_eq_of_mem e₁ c₁ r₁ hsub₁ hu₁ hwB
      have hU₁_open : IsOpen (e₁.symm '' ball c₁ r₁) :=
        e₁.symm.isOpen_image_of_subset_source isOpen_ball hsub₁
      have hpre_open : IsOpen (ball (e u.1) r ∩ (e.target ∩ e.symm ⁻¹' (e₁.symm '' ball c₁ r₁))) :=
        isOpen_ball.inter (e.isOpen_inter_preimage_symm hU₁_open)
      have hz_pre : z ∈ ball (e u.1) r ∩ (e.target ∩ e.symm ⁻¹' (e₁.symm '' ball c₁ r₁)) :=
        ⟨hz, hsub hz, hwB.1⟩
      obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp hpre_open z hz_pre
      refine Filter.mem_of_superset (Metric.ball_mem_nhds z hδ) ?_
      intro ζ hζ
      have hζ_ball : ζ ∈ ball (e u.1) r := (hδ_sub hζ).1
      change (if h : ζ ∈ ball (e u.1) r then
          (⟨e.symm ζ, u.2.trans (qmk (chartBallSegment e (e u.1) r hsub hu ⟨ζ, h, rfl⟩))⟩ : UniversalCoverSpace M p₀)
        else u) ∈ W
      simp only [hζ_ball, ↓reduceDIte]
      apply hBW
      rw [← hB_eq]
      have hsub_δ : ball z δ ⊆ e.target := fun ξ hξ => hsub (hδ_sub hξ).1
      have hz_δ : e.symm z ∈ e.symm '' ball z δ := ⟨z, mem_ball_self hδ, rfl⟩
      have hζ_δ : e.symm ζ ∈ e.symm '' ball z δ := ⟨ζ, hζ, rfl⟩
      have hinc_δ : e.symm '' ball z δ ⊆ e₁.symm '' ball c₁ r₁ := by
        rintro _ ⟨ξ, hξ, rfl⟩; exact (hδ_sub hξ).2.2
      apply universalLiftBall_subset e e₁ z c₁ δ r₁ hsub_δ hsub₁ hz_δ hwB.1 hinc_δ
      refine ⟨hζ_δ, ?_⟩
      change u.2.trans (qmk (chartBallSegment e (e u.1) r hsub hu ⟨ζ, hζ_ball, rfl⟩)) =
        (u.2.trans (qmk (chartBallSegment e (e u.1) r hsub hu ⟨z, hz, rfl⟩))).trans
          (qmk (chartBallSegment e z δ hsub_δ hz_δ hζ_δ))
      rw [qtrans_assoc]
      congr 1
      apply Quotient.sound
      apply chartBall_paths_homotopic e (e u.1) r hsub
      · exact chartBallSegment_mem e (e u.1) r hsub hu ⟨ζ, hζ_ball, rfl⟩
      · intro t
        change (if (t : ℝ) ≤ 1 / 2 then _ else _) ∈ _
        split_ifs
        · exact chartBallSegment_mem e (e u.1) r hsub hu ⟨z, hz, rfl⟩ _
        · have hmem := chartBallSegment_mem e z δ hsub_δ hz_δ hζ_δ
          rcases hmem _ with ⟨ξ, hξ, heq⟩
          exact ⟨ξ, (hδ_sub hξ).1, heq⟩
  }

private theorem universalCoverChart_apply {p₀ : M} (u v : UniversalCoverSpace M p₀) :
    letI := UniversalCoverSpace.topology p₀
    universalCoverChart u v = chartAt ℂ u.1 v.1 := rfl

private theorem universalCoverChart_symm_proj {p₀ : M} (u : UniversalCoverSpace M p₀) {z : ℂ}
    (hz : letI := UniversalCoverSpace.topology p₀; z ∈ (universalCoverChart u).target) :
    letI := UniversalCoverSpace.topology p₀
    ((universalCoverChart u).symm z).1 = (chartAt ℂ u.1).symm z := by
  let _ := UniversalCoverSpace.topology p₀
  have hz' : z ∈ ball (chartAt ℂ u.1 u.1) (universalChartRadius u.1) := hz
  change (if h : z ∈ ball (chartAt ℂ u.1 u.1) (universalChartRadius u.1) then
      (⟨(chartAt ℂ u.1).symm z, _⟩ : UniversalCoverSpace M p₀) else u).1 = _
  simp only [hz', ↓reduceDIte]

/-- ChartedSpace ℂ on `UniversalCoverSpace M p₀`. -/
@[instance_reducible] def UniversalCoverSpace.chartedSpace (p₀ : M) :
    letI := UniversalCoverSpace.topology p₀
    ChartedSpace ℂ (UniversalCoverSpace M p₀) :=
  letI := UniversalCoverSpace.topology p₀
  { atlas := range (universalCoverChart (p₀ := p₀))
    chartAt := universalCoverChart
    mem_chart_source := fun u => mem_universalLiftBall_self u (chartAt ℂ u.1)
      (chartAt ℂ u.1 u.1) (universalChartRadius u.1) (universalChartRadius_sub u.1)
      (universalChart_self_mem u.1)
    chart_mem_atlas := fun u => mem_range_self u }

/-- `UniversalCoverSpace M p₀` inherits a genuine complex-analytic Riemann surface structure
`IsManifold 𝓘(ℂ, ℂ) ω` whose chart transitions agree identically with those of `M`. -/
theorem UniversalCoverSpace.isManifold_complex (p₀ : M) :
    letI := UniversalCoverSpace.topology p₀
    letI := UniversalCoverSpace.chartedSpace p₀
    IsManifold 𝓘(ℂ, ℂ) ω (UniversalCoverSpace M p₀) := by
  let _ := UniversalCoverSpace.topology p₀
  let _ := UniversalCoverSpace.chartedSpace p₀
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨u₁, rfl⟩ ⟨u₂, rfl⟩
  let c₁ := universalCoverChart u₁
  let c₂ := universalCoverChart u₂
  let e₁ := chartAt ℂ u₁.1
  let e₂ := chartAt ℂ u₂.1
  have hM : ContDiffOn ℂ ω (e₁.symm.trans e₂) (e₁.symm.trans e₂).source := by
    have h := (HasGroupoid.compatible (G := contDiffGroupoid ω 𝓘(ℂ, ℂ)) (chart_mem_atlas ℂ u₁.1) (chart_mem_atlas ℂ u₂.1)).1
    change ContDiffOn ℂ ω _ _ at h
    simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
      Function.id_comp, Set.preimage_id, Set.range_id, Set.inter_univ] using h
  have hsub_src : (c₁.symm.trans c₂).source ⊆ (e₁.symm.trans e₂).source := by
    rintro z ⟨hz₁, hz₂⟩
    have h1 : z ∈ e₁.target := universalChartRadius_sub u₁.1 hz₁
    have hproj : (c₁.symm z).1 = e₁.symm z := universalCoverChart_symm_proj u₁ hz₁
    have h2 : e₁.symm z ∈ e₂.source := by
      rw [← hproj]
      rcases hz₂.1 with ⟨w, hw, hwe⟩
      change e₂.symm w = (c₁.symm z).1 at hwe
      rw [← hwe]
      exact e₂.map_target (universalChartRadius_sub u₂.1 hw)
    exact ⟨h1, h2⟩
  have hcongr : EqOn (c₁.symm.trans c₂) (e₁.symm.trans e₂) (c₁.symm.trans c₂).source := by
    intro z hz
    change e₂ (c₁.symm z).1 = e₂ (e₁.symm z)
    rw [universalCoverChart_symm_proj u₁ hz.1]
  have hcd : ContDiffOn ℂ ω (c₁.symm.trans c₂) (c₁.symm.trans c₂).source :=
    (hM.mono hsub_src).congr hcongr
  simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
    Function.id_comp, Set.preimage_id, Set.range_id, Set.inter_univ] using hcd

/-- The covering projection `UniversalCoverSpace M p₀ → M` is a smooth local diffeomorphism. -/
theorem UniversalCoverSpace.isLocalDiffeomorph_proj (p₀ : M) :
    letI := UniversalCoverSpace.topology p₀
    letI := UniversalCoverSpace.chartedSpace p₀
    IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (UniversalCoverSpace.proj (p₀ := p₀)) := by
  let _ := UniversalCoverSpace.topology p₀
  let _ := UniversalCoverSpace.chartedSpace p₀
  let _ := UniversalCoverSpace.isManifold_complex p₀
  intro u
  let c := universalCoverChart u
  let e := chartAt ℂ u.1
  let L : OpenPartialHomeomorph (UniversalCoverSpace M p₀) M := c.trans e.symm
  have hcu : c ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ) ω (UniversalCoverSpace M p₀) :=
    IsManifold.chart_mem_maximalAtlas u
  have heu : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ) ω M :=
    IsManifold.chart_mem_maximalAtlas u.1
  have hc_real : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ c c.source := by
    intro v hv
    obtain ⟨hcont, hd⟩ := contMDiffWithinAt_iff.mp ((contMDiffOn_of_mem_maximalAtlas hcu) v hv)
    exact contMDiffWithinAt_iff.mpr ⟨hcont, (hd.restrict_scalars ℝ).of_le (by simp)⟩
  have hc_inv_real : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ c.symm c.target := by
    intro z hz
    obtain ⟨hcont, hd⟩ := contMDiffWithinAt_iff.mp ((contMDiffOn_symm_of_mem_maximalAtlas hcu) z hz)
    exact contMDiffWithinAt_iff.mpr ⟨hcont, (hd.restrict_scalars ℝ).of_le (by simp)⟩
  have he_real : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e e.source := by
    intro y hy
    obtain ⟨hcont, hd⟩ := contMDiffWithinAt_iff.mp ((contMDiffOn_of_mem_maximalAtlas heu) y hy)
    exact contMDiffWithinAt_iff.mpr ⟨hcont, (hd.restrict_scalars ℝ).of_le (by simp)⟩
  have he_inv_real : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e.symm e.target := by
    intro z hz
    obtain ⟨hcont, hd⟩ := contMDiffWithinAt_iff.mp ((contMDiffOn_symm_of_mem_maximalAtlas heu) z hz)
    exact contMDiffWithinAt_iff.mpr ⟨hcont, (hd.restrict_scalars ℝ).of_le (by simp)⟩
  refine ⟨PartialDiffeomorph.mk L.toPartialEquiv L.open_source L.open_target
    (he_inv_real.comp (hc_real.mono (fun v hv => hv.1)) (fun v hv => hv.2))
    (hc_inv_real.comp (he_real.mono (fun y hy => hy.1)) (fun y hy => hy.2)), ?_, ?_⟩
  · exact ⟨mem_chart_source ℂ u, e.map_source (mem_chart_source ℂ u.1)⟩
  · intro v hv
    change v.1 = e.symm (e v.1)
    rcases hv.1.1 with ⟨z, hz, hze⟩
    rw [← hze, e.right_inv (universalChartRadius_sub u.1 hz)]

/-- Canonical lift of a path `γ : Path p₀ x` to a continuous path in `UniversalCoverSpace M p₀`
from `base p₀` to `⟨x, (qmk (γ))⟩`. -/
def universalLiftPath {p₀ x : M} (γ : Path p₀ x) :
    letI := UniversalCoverSpace.topology p₀
    Path (UniversalCoverSpace.base p₀) (⟨x, (qmk (γ))⟩ : UniversalCoverSpace M p₀) := by
  let _ := UniversalCoverSpace.topology p₀
  let trunc (t : I) : Path p₀ (γ t) :=
    { toFun := fun s => γ ⟨(t : ℝ) * (s : ℝ), mul_nonneg t.2.1 s.2.1, by nlinarith [t.2.1, t.2.2, s.2.1, s.2.2]⟩
      continuous_toFun := γ.continuous.comp (Continuous.subtype_mk
        (continuous_const.mul continuous_subtype_val) _)
      source' := by simp
      target' := by simp }
  let f : I → UniversalCoverSpace M p₀ := fun t => ⟨γ t, qmk (trunc t)⟩
  have htrunc_cont : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro t₀
    rw [ContinuousAt, Filter.tendsto_def]
    intro W hW
    obtain ⟨B, hB_mem, ht₀B, hBW⟩ := (universalLiftBasis_isTopologicalBasis p₀).mem_nhds_iff.mp hW
    rcases hB_mem with ⟨u₁, e₁, he₁, c₁, r₁, hsub₁, hu₁, rfl⟩
    have hB_eq := universalLiftBall_eq_of_mem e₁ c₁ r₁ hsub₁ hu₁ ht₀B
    have hU₁_open : IsOpen (e₁.symm '' ball c₁ r₁) :=
      e₁.symm.isOpen_image_of_subset_source isOpen_ball hsub₁
    have hpre : IsOpen (γ ⁻¹' (e₁.symm '' ball c₁ r₁)) := hU₁_open.preimage γ.continuous
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp hpre t₀ ht₀B.1
    refine Filter.mem_of_superset (Metric.ball_mem_nhds t₀ hδ) ?_
    intro t ht
    apply hBW
    rw [← hB_eq]
    have htU : γ t ∈ e₁.symm '' ball c₁ r₁ := hδ_sub ht
    refine ⟨htU, ?_⟩
    let segγ : Path (γ t₀) (γ t) :=
      { toFun := fun s => γ ⟨(1 - (s : ℝ)) * (t₀ : ℝ) + (s : ℝ) * (t : ℝ),
          by nlinarith [s.2.1, s.2.2, t₀.2.1, t.2.1],
          by nlinarith [s.2.1, s.2.2, t₀.2.2, t.2.2]⟩
        continuous_toFun := γ.continuous.comp (Continuous.subtype_mk
          (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
            (continuous_subtype_val.mul continuous_const)) _)
        source' := by simp
        target' := by simp }
    have hsegγ_in : ∀ s, segγ s ∈ e₁.symm '' ball c₁ r₁ := by
      intro s
      apply hδ_sub
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      have hd : |(t : ℝ) - (t₀ : ℝ)| < δ := by
        simpa [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] using ht
      have heq : (1 - (s : ℝ)) * (t₀ : ℝ) + (s : ℝ) * (t : ℝ) - (t₀ : ℝ) = (s : ℝ) * ((t : ℝ) - (t₀ : ℝ)) := by ring
      rw [heq, abs_mul, abs_of_nonneg s.2.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) s.2.2).trans_lt hd
    have hseg_hom : (qmk (segγ) : Path.Homotopic.Quotient (γ t₀) (γ t)) =
        (qmk (chartBallSegment e₁ c₁ r₁ hsub₁ ht₀B.1 htU)) :=
      Quotient.sound (chartBall_paths_homotopic e₁ c₁ r₁ hsub₁ segγ _ hsegγ_in
        (chartBallSegment_mem e₁ c₁ r₁ hsub₁ ht₀B.1 htU))
    rw [← hseg_hom]
    apply Quotient.sound
    let α : I → I := fun s => ⟨(t : ℝ) * (s : ℝ), mul_nonneg t.2.1 s.2.1, by nlinarith [t.2.1, t.2.2, s.2.1, s.2.2]⟩
    let βR : I → ℝ := fun s =>
      if (s : ℝ) ≤ 1 / 2 then (t₀ : ℝ) * (2 * (s : ℝ))
      else (1 - (2 * (s : ℝ) - 1)) * (t₀ : ℝ) + (2 * (s : ℝ) - 1) * (t : ℝ)
    have hβR_mem : ∀ s : I, βR s ∈ Set.Icc (0 : ℝ) 1 := fun s => by
      dsimp only [βR]
      split_ifs with hs
      · exact ⟨by nlinarith [t₀.2.1, s.2.1], by nlinarith [t₀.2.1, t₀.2.2, s.2.1, hs]⟩
      · exact ⟨by nlinarith [t₀.2.1, t.2.1, s.2.2, not_le.mp hs],
          by nlinarith [t₀.2.2, t.2.2, s.2.2, not_le.mp hs]⟩
    let β : I → I := fun s => ⟨βR s, hβR_mem s⟩
    have hα_cont : Continuous α := Continuous.subtype_mk (continuous_const.mul continuous_subtype_val) _
    have hβ_cont : Continuous β := by
      apply Continuous.subtype_mk
      exact Continuous.if_le (continuous_const.mul (continuous_const.mul continuous_subtype_val))
        (((continuous_const.sub ((continuous_const.mul continuous_subtype_val).sub continuous_const)).mul continuous_const).add
          (((continuous_const.mul continuous_subtype_val).sub continuous_const).mul continuous_const))
        continuous_subtype_val continuous_const (fun s hs => by rw [hs]; ring)
    refine ⟨{
      toFun := fun st => γ ⟨(1 - (st.1 : ℝ)) * (α st.2 : ℝ) + (st.1 : ℝ) * (β st.2 : ℝ),
        by nlinarith [st.1.2.1, st.1.2.2, (α st.2).2.1, (β st.2).2.1],
        by nlinarith [st.1.2.1, st.1.2.2, (α st.2).2.2, (β st.2).2.2]⟩
      continuous_toFun := γ.continuous.comp (Continuous.subtype_mk
        (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
            (continuous_subtype_val.comp (hα_cont.comp continuous_snd))).add
          ((continuous_subtype_val.comp continuous_fst).mul
            (continuous_subtype_val.comp (hβ_cont.comp continuous_snd)))) _)
      map_zero_left := fun s => by simp [trunc, α]
      map_one_left := fun s => by
        simp only [Set.Icc.coe_one, sub_self, zero_mul, zero_add, one_mul]
        change γ (β s) = if (s : ℝ) ≤ 1 / 2 then (trunc t₀).extend (2 * (s : ℝ)) else segγ.extend (2 * (s : ℝ) - 1)
        by_cases hs : (s : ℝ) ≤ 1 / 2
        · let s2 : I := ⟨2 * (s : ℝ), by linarith [s.2.1], by linarith⟩
          have he : (trunc t₀).extend (2 * (s : ℝ)) = trunc t₀ s2 := Path.extend_apply (trunc t₀) s2.2
          simp only [hs, ↓reduceIte, he]
          exact congrArg γ (Subtype.ext (by simp only [β, βR, hs, ↓reduceIte, s2]))
        · let s2 : I := ⟨2 * (s : ℝ) - 1, by linarith [not_le.mp hs], by linarith [s.2.2]⟩
          have he : segγ.extend (2 * (s : ℝ) - 1) = segγ s2 := Path.extend_apply segγ s2.2
          simp only [hs, ↓reduceIte, he]
          exact congrArg γ (Subtype.ext (by simp only [β, βR, hs, ↓reduceIte, s2]))
      prop' := fun u s hs => by
        rcases hs with rfl | rfl
        · simp [α, β, βR, trunc]
        · have h12 : ¬ ((1 : ℝ) ≤ 1 / 2) := by norm_num
          have hβ1 : (β 1 : ℝ) = (t : ℝ) := by
            simp only [β, βR, Set.Icc.coe_one, h12, ↓reduceIte]
            ring
          have hα1 : (α 1 : ℝ) = (t : ℝ) := by simp [α]
          exact congrArg γ (Subtype.ext (by
            change (1 - (u : ℝ)) * (α 1 : ℝ) + (u : ℝ) * (β 1 : ℝ) = (t : ℝ) * (1 : ℝ)
            rw [hα1, hβ1]; ring))
    }⟩
  refine {
    toFun := f
    continuous_toFun := htrunc_cont
    source' := by
      apply Sigma.ext γ.source
      have hconst : ∀ s, trunc 0 s = p₀ := fun s => by simp [trunc]
      have haux : ∀ (y : M) (hy : p₀ = y) (δ : Path p₀ y), (∀ s, δ s = p₀) →
          HEq (qmk (δ) : Path.Homotopic.Quotient p₀ y) (qmk (Path.refl p₀) : Path.Homotopic.Quotient p₀ p₀) := by
        rintro _ rfl δ hδ
        refine heq_of_eq (Quotient.sound ?_)
        have hpeq : δ = Path.refl p₀ := by ext s; exact hδ s
        rw [hpeq]
      exact haux (γ 0) γ.source.symm (trunc 0) hconst
    target' := by
      apply Sigma.ext γ.target
      have haux : ∀ (y : M) (hy : x = y) (δ : Path p₀ y), (∀ s, δ s = γ s) →
          HEq (qmk (δ) : Path.Homotopic.Quotient p₀ y) (qmk (γ) : Path.Homotopic.Quotient p₀ x) := by
        rintro _ rfl δ hδ
        refine heq_of_eq (Quotient.sound ?_)
        have hpeq : δ = γ := by ext s; exact hδ s
        rw [hpeq]
      exact haux (γ 1) γ.target.symm (trunc 1) (fun s => by simp [trunc])
  }

theorem UniversalCoverSpace.pathConnectedSpace (p₀ : M) :
    letI := UniversalCoverSpace.topology p₀
    PathConnectedSpace (UniversalCoverSpace M p₀) := by
  let _ := UniversalCoverSpace.topology p₀
  have hbase (u : UniversalCoverSpace M p₀) : Joined (UniversalCoverSpace.base p₀) u := by
    rcases u with ⟨x, α⟩
    induction α using Quotient.ind with
    | _ γ => exact ⟨universalLiftPath γ⟩
  exact ⟨⟨UniversalCoverSpace.base p₀⟩, fun u v => (hbase u).symm.trans (hbase v)⟩

theorem UniversalCoverSpace.simplyConnectedSpace (p₀ : M) :
    letI := UniversalCoverSpace.topology p₀
    SimplyConnectedSpace (UniversalCoverSpace M p₀) := by
  let _ := UniversalCoverSpace.topology p₀
  let _ := UniversalCoverSpace.pathConnectedSpace p₀
  rw [simply_connected_iff_loops_nullhomotopic]
  refine ⟨inferInstance, fun u Γ => ?_⟩
  obtain ⟨P⟩ := PathConnectedSpace.joined (UniversalCoverSpace.base p₀) u
  suffices hbase : ∀ Λ : Path (UniversalCoverSpace.base p₀) (UniversalCoverSpace.base p₀),
      Path.Homotopic Λ (Path.refl (UniversalCoverSpace.base p₀)) by
    have hconj := hbase ((P.trans Γ).trans P.symm)
    have hq : (qmk ((P.trans Γ).trans P.symm) : Path.Homotopic.Quotient _ _) = (qmk (Path.refl _)) :=
      Quotient.sound hconj
    have hq2 := congrArg (fun a => ((qmk P.symm).trans a).trans (qmk P)) hq
    have hL : (qmk P.symm : Path.Homotopic.Quotient u _).trans (qmk P) = qmk (Path.refl u) :=
      qsymm_trans P
    have hq3 : (qmk Γ : Path.Homotopic.Quotient u u) = qmk (Path.refl u) := by
      calc (qmk Γ : Path.Homotopic.Quotient u u)
          = ((qmk (Path.refl u)).trans (qmk Γ)).trans (qmk (Path.refl u)) := by
            rw [qrefl_trans, qtrans_refl]
        _ = (((qmk P.symm).trans (qmk P)).trans (qmk Γ)).trans ((qmk P.symm).trans (qmk P)) := by rw [hL]
        _ = ((qmk P.symm).trans (((qmk P).trans (qmk Γ)).trans (qmk P.symm))).trans (qmk P) := by
            simp only [qtrans_assoc]
        _ = ((qmk P.symm).trans (qmk (Path.refl _))).trans (qmk P) := hq2
        _ = qmk (Path.refl u) := by rw [qtrans_refl, hL]
    exact Quotient.exact hq3
  intro Λ
  let hcov := UniversalCoverSpace.isCoveringMap_proj p₀
  let γ : Path p₀ p₀ := Λ.map (UniversalCoverSpace.continuous_proj p₀)
  let Λ' : Path (UniversalCoverSpace.base p₀) ⟨p₀, qmk γ⟩ := universalLiftPath γ
  have hproj_eq : UniversalCoverSpace.proj ∘ Λ.toFun =
      UniversalCoverSpace.proj ∘ Λ'.toFun := by
    funext t; rfl
  have hΛ_eq : Λ.toFun = Λ'.toFun :=
    hcov.eq_of_comp_eq Λ.continuous Λ'.continuous hproj_eq 0 (Λ.source.trans Λ'.source.symm)
  have hend : (UniversalCoverSpace.base p₀ : UniversalCoverSpace M p₀) = ⟨p₀, (qmk (γ))⟩ := by
    have h1 : Λ.toFun 1 = Λ'.toFun 1 := congrFun hΛ_eq 1
    exact Λ.target'.symm.trans (h1.trans Λ'.target')
  have hγ_null : (qmk (γ) : Path.Homotopic.Quotient p₀ p₀) = (qmk (Path.refl p₀)) := by
    have := eq_of_heq (Sigma.mk.inj_iff.mp hend.symm).2
    exact this
  obtain ⟨H⟩ := Quotient.exact hγ_null
  have hconv : Convex ℝ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    (convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)
  have _ : ContractibleSpace (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    hconv.contractibleSpace ⟨(0, 0), ⟨left_mem_Icc.mpr zero_le_one, left_mem_Icc.mpr zero_le_one⟩⟩
  have _ : ContractibleSpace (I × I) :=
    (Homeomorph.Set.prod (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1)).symm.contractibleSpace
  have _ : LocallyPathConnectedSpace I := by
    refine LocallyPathConnectedSpace.of_bases (fun a => Metric.nhds_basis_ball (x := a)) ?_
    intro a r hr
    refine ⟨a, Metric.mem_ball_self hr, fun b hb => ?_⟩
    refine ⟨{
      toFun := fun s => ⟨(1 - (s : ℝ)) * (a : ℝ) + (s : ℝ) * (b : ℝ),
        by nlinarith [s.2.1, s.2.2, a.2.1, b.2.1],
        by nlinarith [s.2.1, s.2.2, a.2.2, b.2.2]⟩
      continuous_toFun := Continuous.subtype_mk
        (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
          (continuous_subtype_val.mul continuous_const)) _
      source' := by ext; simp
      target' := by ext; simp
    }, fun s => ?_⟩
    change dist ((1 - (s : ℝ)) * (a : ℝ) + (s : ℝ) * (b : ℝ)) (a : ℝ) < r
    rw [Real.dist_eq]
    have hsub : (1 - (s : ℝ)) * (a : ℝ) + (s : ℝ) * (b : ℝ) - (a : ℝ) = (s : ℝ) * ((b : ℝ) - (a : ℝ)) := by ring
    rw [hsub, abs_mul, abs_of_nonneg s.2.1]
    have hba : |(b : ℝ) - (a : ℝ)| < r := by simpa [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] using hb
    exact (mul_le_of_le_one_left (abs_nonneg _) s.2.2).trans_lt hba
  obtain ⟨Hlift, ⟨hHlift0, hHliftproj⟩, _⟩ := hcov.existsUnique_continuousMap_lifts H.toContinuousMap
    (0, 0) (UniversalCoverSpace.base p₀)
    (by change p₀ = H.toFun (0, 0); rw [H.map_zero_left 0]; exact γ.source.symm)
  have hHlift_left : ∀ t : I, Hlift (0, t) = Λ t := fun t => by
    have heq := hcov.eq_of_comp_eq
      (Hlift.continuous.comp (continuous_const.prodMk continuous_id)) Λ.continuous
      (funext fun s => (congrFun hHliftproj (0, s)).trans (H.map_zero_left s)) 0
      (hHlift0.trans Λ.source.symm)
    exact congrFun heq t
  have hHlift_src : ∀ s : I, Hlift (s, 0) = UniversalCoverSpace.base p₀ := fun s => by
    have heq := hcov.eq_of_comp_eq
      (Hlift.continuous.comp (continuous_id.prodMk continuous_const))
      (continuous_const (y := UniversalCoverSpace.base p₀))
      (funext fun u => (congrFun hHliftproj (u, 0)).trans ((H.prop' u 0 (Or.inl rfl)).trans γ.source)) 0 hHlift0
    exact congrFun heq s
  have hHlift_tgt : ∀ s : I, Hlift (s, 1) = UniversalCoverSpace.base p₀ := fun s => by
    have h01 : Hlift (0, 1) = UniversalCoverSpace.base p₀ := (hHlift_left 1).trans Λ.target
    have heq := hcov.eq_of_comp_eq
      (Hlift.continuous.comp (continuous_id.prodMk continuous_const))
      (continuous_const (y := UniversalCoverSpace.base p₀))
      (funext fun u => (congrFun hHliftproj (u, 1)).trans ((H.prop' u 1 (Or.inr rfl)).trans γ.target)) 0 h01
    exact congrFun heq s
  have hHlift_right : ∀ t : I, Hlift (1, t) = UniversalCoverSpace.base p₀ := fun t => by
    have heq := hcov.eq_of_comp_eq
      (Hlift.continuous.comp (continuous_const.prodMk continuous_id))
      (continuous_const (y := UniversalCoverSpace.base p₀))
      (funext fun u => (congrFun hHliftproj (1, u)).trans (H.map_one_left u)) 0 (hHlift_src 1)
    exact congrFun heq t
  exact ⟨{
    toContinuousMap := Hlift
    map_zero_left := hHlift_left
    map_one_left := hHlift_right
    prop' := fun s t ht => by
      rcases ht with rfl | rfl
      · exact (hHlift_src s).trans Λ.source.symm
      · exact (hHlift_tgt s).trans Λ.target.symm
  }⟩

theorem UniversalCoverSpace.noncompactSpace [PathConnectedSpace M] [NoncompactSpace M] (p₀ : M) :
    letI := UniversalCoverSpace.topology p₀
    NoncompactSpace (UniversalCoverSpace M p₀) := by
  let _ := UniversalCoverSpace.topology p₀
  rw [← not_compactSpace_iff]
  intro hcomp
  have hsurj : Surjective (UniversalCoverSpace.proj (p₀ := p₀)) := fun x =>
    ⟨⟨x, (qmk (PathConnectedSpace.somePath p₀ x))⟩, rfl⟩
  have hM : IsCompact (univ : Set M) := by
    rw [← hsurj.range_eq]
    exact isCompact_range (UniversalCoverSpace.continuous_proj p₀)
  exact not_compactSpace_iff.mpr inferInstance (isCompact_univ_iff.mp hM)

end SmoothUniversalCover

end TwoAxisHelicoid.Paper
