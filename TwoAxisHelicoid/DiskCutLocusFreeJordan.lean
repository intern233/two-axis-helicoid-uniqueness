import TwoAxisHelicoid.Vendor.Schoenflies.JordanClosed
import TwoAxisHelicoid.ComplexExteriorConnected
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Jordan domains in a topological disk, and simple subloops

Topological inputs for TwoAxisHelicoid/DiskCutLocusFreeLocal.

* `disk_cut_free_jordan_domain`: a loop `ψ : [s, t] → X` (continuous, injective on `[s, t)`,
  closing up) inside an open set `V ≃ₜ D` bounds an open set `Ω` whose closure lies in `V`, with
  `frontier Ω` equal to the loop and the loop in the closure of `V ∖ closure Ω`. This is the
  Jordan curve theorem of the vendored Schoenflies development (`Schoenflies.jordan_curve_theorem`)
  transported through `V ≃ₜ D ⊂ ℂ ≃ₜ ℝ²`.
* `disk_cut_free_meets_frontier`: a path meeting `Ω` and the complement of `closure Ω` meets
  `frontier Ω`.
* `disk_cut_free_simple_subloop`: a locally injective loop on `[a, b]` contains a simple loop: a
  subinterval `[s, t]` with `ψ s = ψ t` on which `ψ` is injective on `[s, t)`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Filter Metric Topology
open scoped Topology unitInterval

/-- A path from a point of an open set `Ω` to a point outside `closure Ω` meets `frontier Ω`. -/
theorem disk_cut_free_meets_frontier {X : Type*} [TopologicalSpace X] {Ω : Set X}
    (openΩ : IsOpen Ω) {γ : ℝ → X} {a b : ℝ} (cont : ContinuousOn γ (Icc a b))
    {τ₁ τ₂ : ℝ} (h₁ : τ₁ ∈ Icc a b) (h₂ : τ₂ ∈ Icc a b) (in₁ : γ τ₁ ∈ Ω)
    (out₂ : γ τ₂ ∉ closure Ω) : ∃ τ ∈ Icc a b, γ τ ∈ frontier Ω := by
  by_contra none
  push Not at none
  have pre : IsPreconnected (γ '' Icc a b) := isPreconnected_Icc.image γ cont
  have cover : γ '' Icc a b ⊆ Ω ∪ (closure Ω)ᶜ := by
    rintro _ ⟨τ, hτ, rfl⟩
    by_cases h : γ τ ∈ Ω
    · exact Or.inl h
    · right
      intro hc
      exact none τ hτ ⟨hc, by rw [openΩ.interior_eq]; exact h⟩
  have disj : Disjoint Ω (closure Ω)ᶜ :=
    disjoint_compl_right.mono_left subset_closure
  have sub := pre.subset_left_of_subset_union openΩ isClosed_closure.isOpen_compl disj cover
    ⟨γ τ₁, ⟨τ₁, h₁, rfl⟩, in₁⟩
  exact out₂ (subset_closure (sub ⟨τ₂, h₂, rfl⟩))

/-- **A locally injective loop contains a simple loop.** -/
theorem disk_cut_free_simple_subloop {X : Type*} [TopologicalSpace X] [T2Space X]
    {ψ : ℝ → X} {a b : ℝ} (hab : a < b) (cont : ContinuousOn ψ (Icc a b))
    (local_inj : ∀ x ∈ Icc a b, ∃ δ > 0, InjOn ψ (Icc a b ∩ ball x δ))
    (closes : ψ a = ψ b) :
    ∃ s t : ℝ, a ≤ s ∧ s < t ∧ t ≤ b ∧ ψ s = ψ t ∧ InjOn ψ (Ico s t) := by
  -- a uniform injectivity radius
  choose! δ δpos inj using local_inj
  obtain ⟨δ₀, δ₀pos, leb⟩ := lebesgue_number_lemma_of_metric (isCompact_Icc (a := a) (b := b))
    (c := fun x : Icc a b => ball (x : ℝ) (δ x)) (fun _ => isOpen_ball)
    (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (δpos x hx)⟩)
  have uniform : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, dist x y < δ₀ → ψ x = ψ y → x = y := by
    intro x hx y hy hxy same
    obtain ⟨i, hi⟩ := leb x hx
    exact inj i i.2 ⟨hx, hi (mem_ball_self δ₀pos)⟩ ⟨hy, hi (mem_ball_comm.mp hxy)⟩ same
  -- the closed set of returning pairs, separated by at least `δ₀`
  set P : Set (ℝ × ℝ) := {q | q ∈ Icc a b ×ˢ Icc a b ∧ q.1 + δ₀ ≤ q.2 ∧ ψ q.1 = ψ q.2} with hP
  have contPair : ContinuousOn (fun q : ℝ × ℝ => (ψ q.1, ψ q.2)) (Icc a b ×ˢ Icc a b) :=
    (cont.comp continuousOn_fst (fun q hq => hq.1)).prodMk
      (cont.comp continuousOn_snd (fun q hq => hq.2))
  have closedEq : IsClosed (Icc a b ×ˢ Icc a b ∩
      (fun q : ℝ × ℝ => (ψ q.1, ψ q.2)) ⁻¹' {z : X × X | z.1 = z.2}) :=
    contPair.preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_Icc) isClosed_diagonal
  have closedP : IsClosed P := by
    have gap : IsClosed {q : ℝ × ℝ | q.1 + δ₀ ≤ q.2} :=
      isClosed_le (continuous_fst.add continuous_const) continuous_snd
    have : P = (Icc a b ×ˢ Icc a b ∩
        (fun q : ℝ × ℝ => (ψ q.1, ψ q.2)) ⁻¹' {z : X × X | z.1 = z.2}) ∩
        {q : ℝ × ℝ | q.1 + δ₀ ≤ q.2} := by
      ext q
      simp only [hP, mem_inter_iff, mem_ofPred_eq, mem_preimage]
      tauto
    rw [this]
    exact closedEq.inter gap
  have compactP : IsCompact P :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset closedP (fun q hq => hq.1)
  have far : a + δ₀ ≤ b := by
    by_contra near
    rw [not_le] at near
    have := uniform a ⟨le_rfl, hab.le⟩ b ⟨hab.le, le_rfl⟩
      (by rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hab)]; linarith) closes
    exact hab.ne this
  have neP : P.Nonempty :=
    ⟨(a, b), ⟨⟨le_rfl, hab.le⟩, ⟨hab.le, le_rfl⟩⟩, far, closes⟩
  obtain ⟨q, hq, minimal⟩ := compactP.exists_isMinOn neP
    ((continuous_snd.sub continuous_fst).continuousOn)
  refine ⟨q.1, q.2, hq.1.1.1, by linarith [hq.2.1], hq.1.2.2, hq.2.2, ?_⟩
  -- injectivity on `[s, t)`
  have core : ∀ x ∈ Ico q.1 q.2, ∀ y ∈ Ico q.1 q.2, x < y → ψ x = ψ y → False := by
    intro x hx y hy hxy same
    have xI : x ∈ Icc a b := ⟨hq.1.1.1.trans hx.1, hx.2.le.trans hq.1.2.2⟩
    have yI : y ∈ Icc a b := ⟨hq.1.1.1.trans hy.1, hy.2.le.trans hq.1.2.2⟩
    by_cases close : y - x < δ₀
    · have := uniform x xI y yI (by rw [Real.dist_eq, abs_sub_comm,
        abs_of_pos (sub_pos.mpr hxy)]; exact close) same
      exact hxy.ne this
    · rw [not_lt] at close
      have mem : (x, y) ∈ P := ⟨⟨xI, yI⟩, by simp only; linarith, same⟩
      have le : q.2 - q.1 ≤ (x, y).2 - (x, y).1 := minimal mem
      simp only at le
      have : y - x < q.2 - q.1 := by linarith [hx.1, hy.2]
      linarith
  intro x hx y hy same
  rcases lt_trichotomy x y with lt | eq | gt
  · exact (core x hx y hy lt same).elim
  · exact eq
  · exact (core y hy x hx gt same.symm).elim

/-- **Jordan domains in a topological disk.** A loop inside an open set `V ≃ₜ D` bounds an open
set `Ω` with `closure Ω ⊆ V`, `frontier Ω` the loop, and the loop in `closure (V ∖ closure Ω)`. -/
theorem disk_cut_free_jordan_domain {X : Type*} [TopologicalSpace X] [T2Space X]
    {V : Set X} (openV : IsOpen V) (h : V ≃ₜ ball (0:ℂ) 1)
    {ψ : ℝ → X} {s t : ℝ} (hst : s < t) (cont : ContinuousOn ψ (Icc s t))
    (inj : InjOn ψ (Ico s t)) (closes : ψ s = ψ t) (inside : ψ '' Icc s t ⊆ V) :
    ∃ Ω : Set X, IsOpen Ω ∧ Ω.Nonempty ∧ closure Ω ⊆ V ∧ frontier Ω = ψ '' Icc s t ∧
      ψ '' Icc s t ⊆ closure (V \ closure Ω) := by
  classical
  set e : ℂ ≃ₜ Schoenflies.Plane := Complex.orthonormalBasisOneI.repr.toHomeomorph with he
  set Φ : V → Schoenflies.Plane := fun x => e (h x : ℂ) with hΦ
  have Φopen : IsOpenEmbedding Φ :=
    e.isOpenEmbedding.comp (isOpen_ball.isOpenEmbedding_subtypeVal.comp h.isOpenEmbedding)
  have Φinj : Injective Φ := Φopen.injective
  have Φrange : range Φ = e '' ball (0:ℂ) 1 := by
    ext x
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨h v, (h v).2, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨h.symm ⟨z, hz⟩, by simp [hΦ]⟩
  -- the planar loop
  set c : ℝ → ℝ := fun r => (projIcc s t hst.le (s + r * (t - s)) : ℝ) with hc
  have cmem (r : ℝ) : c r ∈ Icc s t := (projIcc s t hst.le (s + r * (t - s))).2
  have cCont : Continuous c :=
    continuous_subtype_val.comp (continuous_projIcc.comp
      (continuous_const.add (continuous_id.mul continuous_const)))
  have ψc : Continuous fun r => ψ (c r) := cont.comp_continuous cCont cmem
  set f : ℝ → Schoenflies.Plane := fun r => Φ ⟨ψ (c r), inside ⟨c r, cmem r, rfl⟩⟩ with hf
  have fCont : Continuous f := Φopen.continuous.comp (ψc.subtype_mk _)
  have cAt (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) : c r = s + r * (t - s) := by
    have mem : s + r * (t - s) ∈ Icc s t :=
      ⟨by nlinarith [hr.1, hst], by nlinarith [hr.2, hst]⟩
    simp only [hc, projIcc_of_mem _ mem]
  have loop : Schoenflies.IsLoop f := by
    refine ⟨fCont.continuousOn, ?_, ?_⟩
    · have h0 := cAt 0 ⟨le_rfl, zero_le_one⟩
      have h1 := cAt 1 ⟨zero_le_one, le_rfl⟩
      simp only [zero_mul, add_zero, one_mul, add_sub_cancel] at h0 h1
      simp only [hf]
      congr 2
      rw [h0, h1, closes]
    · intro r hr r' hr' same
      have rI : r ∈ Icc (0:ℝ) 1 := ⟨hr.1, hr.2.le⟩
      have rI' : r' ∈ Icc (0:ℝ) 1 := ⟨hr'.1, hr'.2.le⟩
      have val := congrArg Subtype.val (Φinj same)
      simp only at val
      have lt (ρ : ℝ) (hρ : ρ ∈ Ico (0:ℝ) 1) : c ρ ∈ Ico s t := by
        rw [cAt ρ ⟨hρ.1, hρ.2.le⟩]
        exact ⟨by nlinarith [hρ.1, hst], by nlinarith [hρ.2, hst]⟩
      have := inj (lt r hr) (lt r' hr') val
      rw [cAt r rI, cAt r' rI'] at this
      have pos : 0 < t - s := sub_pos.mpr hst
      have : r * (t - s) = r' * (t - s) := by linarith
      exact mul_right_cancel₀ pos.ne' this
  set C : Set Schoenflies.Plane := f '' Icc 0 1 with hC
  have jordan : Schoenflies.IsJordanCurve C := ⟨f, loop, rfl⟩
  have sep := Schoenflies.jordan_curve_theorem jordan
  set ins := Schoenflies.inside C with hins
  set out := Schoenflies.outside C with hout
  have insOpen : IsOpen ins := sep.isOpen_inside
  have outOpen : IsOpen out := sep.isOpen_outside
  have disjIO : Disjoint ins out := Schoenflies.disjoint_inside_outside
  have unionIO : ins ∪ out = Cᶜ := Schoenflies.inside_union_outside C
  have insClosure : closure ins = ins ∪ C := (Schoenflies.IsRegionOf.inside C).closure_eq sep
  have outClosure : C ⊆ closure out := (Schoenflies.IsRegionOf.outside C).subset_closure sep
  have curveΦ (x : V) : Φ x ∈ C ↔ (x : X) ∈ ψ '' Icc s t := by
    constructor
    · rintro ⟨r, hr, hfr⟩
      have := Φinj hfr
      exact ⟨c r, cmem r, by rw [← this]⟩
    · rintro ⟨τ, hτ, hψτ⟩
      have pos : 0 < t - s := sub_pos.mpr hst
      refine ⟨(τ - s) / (t - s), ⟨div_nonneg (sub_nonneg.mpr hτ.1) pos.le,
        (div_le_one pos).mpr (by linarith [hτ.2])⟩, ?_⟩
      have eq : c ((τ - s) / (t - s)) = τ := by
        rw [cAt _ ⟨div_nonneg (sub_nonneg.mpr hτ.1) pos.le,
          (div_le_one pos).mpr (by linarith [hτ.2])⟩]
        field_simp
        ring
      simp only [hf]
      congr 1
      exact Subtype.ext (by simp only; rw [eq, hψτ])
  have CinRange : C ⊆ range Φ := by
    rintro _ ⟨r, -, rfl⟩
    exact ⟨_, rfl⟩
  -- the exterior of the unit disk lies outside the curve
  set T : Set Schoenflies.Plane := e '' {z : ℂ | 1 < ‖z‖} with hT
  have Tpre : IsPreconnected T :=
    (complex_norm_exterior_isPreconnected zero_le_one).image e e.continuous.continuousOn
  have Tdisj : Disjoint T C := by
    rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ hC'
    obtain ⟨v, hv⟩ := CinRange hC'
    have hv' : e (h v : ℂ) = e z := hv
    have := e.injective hv'
    have small : ‖(h v : ℂ)‖ < 1 := mem_ball_zero_iff.mp (h v).2
    rw [this] at small
    exact (lt_irrefl _ (hz.trans small))
  have Tunbdd : ¬ Bornology.IsBounded T := by
    intro bdd
    obtain ⟨R, hR⟩ := bdd.subset_closedBall 0
    let z : ℂ := ((max R 0 + 2 : ℝ) : ℂ)
    have hz : 1 < ‖z‖ := by
      simp only [z, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_pos (by positivity)]
      linarith [le_max_right R 0]
    have mem := hR ⟨z, hz, rfl⟩
    rw [mem_closedBall, dist_zero_right] at mem
    have norm_e : ‖e z‖ = ‖z‖ := Complex.orthonormalBasisOneI.repr.norm_map z
    rw [norm_e] at mem
    simp only [z, Complex.norm_real, Real.norm_eq_abs] at mem
    rw [abs_of_pos (by positivity)] at mem
    linarith [le_max_left R 0]
  have Tout : T ⊆ out := by
    have cover : T ⊆ ins ∪ out := by
      rw [unionIO]
      exact fun x hx hxC => Set.disjoint_left.mp Tdisj hx hxC
    rcases (IsPreconnected.subset_or_subset insOpen outOpen disjIO cover Tpre) with sub | sub
    · exact absurd (sep.isBounded_inside.subset sub) Tunbdd
    · exact sub
  -- the inside lies in the image of `V`
  have insRange : ins ⊆ range Φ := by
    intro x hx
    rw [Φrange]
    by_contra notIn
    have big : 1 ≤ ‖e.symm x‖ := by
      by_contra small
      rw [not_le] at small
      exact notIn ⟨e.symm x, mem_ball_zero_iff.mpr small, e.apply_symm_apply x⟩
    have inClosure : x ∈ closure T := by
      have lim : Tendsto (fun n : ℕ => e ((1 + 1 / ((n:ℝ) + 1)) • e.symm x)) atTop (𝓝 x) := by
        have scal : Tendsto (fun n : ℕ => (1:ℝ) + 1 / ((n:ℝ) + 1)) atTop (𝓝 1) := by
          have this : Tendsto (fun n : ℕ => 1 / ((n:ℝ) + 1)) atTop (𝓝 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          simpa using (tendsto_const_nhds (x := (1:ℝ))).add this
        have h' := ((scal.smul_const (e.symm x)).comp tendsto_id)
        rw [one_smul] at h'
        have := (e.continuous.tendsto _).comp h'
        rw [e.apply_symm_apply] at this
        exact this
      refine mem_closure_of_tendsto lim (Eventually.of_forall fun n => ?_)
      refine ⟨(1 + 1 / ((n:ℝ) + 1)) • e.symm x, ?_, rfl⟩
      show 1 < ‖(1 + 1 / ((n:ℝ) + 1)) • e.symm x‖
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      have pos : 0 < 1 / ((n:ℝ) + 1) := by positivity
      nlinarith
    obtain ⟨y, hyIns, hyT⟩ := _root_.mem_closure_iff.mp inClosure ins insOpen hx
    exact Set.disjoint_left.mp disjIO hyIns (Tout hyT)
  have closureRange : closure ins ⊆ range Φ := by
    rw [insClosure]
    exact union_subset insRange CinRange
  have closureCompact : IsCompact (closure ins) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure sep.isBounded_inside.closure
  -- the domain in `X`
  set ΩV : Set V := Φ ⁻¹' ins with hΩV
  set KV : Set V := Φ ⁻¹' closure ins with hKV
  set Ω : Set X := Subtype.val '' ΩV with hΩ
  set K : Set X := Subtype.val '' KV with hK
  have ΩOpen : IsOpen Ω :=
    openV.isOpenMap_subtype_val _ (insOpen.preimage Φopen.continuous)
  have KVcompact : IsCompact KV :=
    Φopen.isInducing.isCompact_preimage' closureCompact closureRange
  have Kcompact : IsCompact K := KVcompact.image continuous_subtype_val
  have Kclosed : IsClosed K := Kcompact.isClosed
  have ΩK : Ω ⊆ K := image_mono (preimage_mono subset_closure)
  have KV' : K ⊆ V := by rintro _ ⟨v, -, rfl⟩; exact v.2
  -- points of `K` are limits of points of `Ω`
  have approx {S : Set Schoenflies.Plane} (v : V) (hv : Φ v ∈ closure S) :
      (v : X) ∈ closure (Subtype.val '' (Φ ⁻¹' S)) := by
    rw [_root_.mem_closure_iff]
    intro U hU hvU
    have openΦU : IsOpen (Φ '' (Subtype.val ⁻¹' U)) :=
      Φopen.isOpenMap _ (hU.preimage continuous_subtype_val)
    obtain ⟨_, ⟨w, hwU, rfl⟩, hwS⟩ := _root_.mem_closure_iff.mp hv _ openΦU ⟨v, hvU, rfl⟩
    exact ⟨w, hwU, w, hwS, rfl⟩
  have closureΩ : closure Ω = K := by
    apply le_antisymm (closure_minimal ΩK Kclosed)
    rintro _ ⟨v, hv, rfl⟩
    exact approx v hv
  refine ⟨Ω, ΩOpen, ?_, closureΩ ▸ KV', ?_, ?_⟩
  · obtain ⟨x, hx⟩ := sep.isConnected_inside.nonempty
    obtain ⟨v, rfl⟩ := insRange hx
    exact ⟨(v : X), v, hx, rfl⟩
  · rw [frontier, closureΩ, ΩOpen.interior_eq]
    ext y
    constructor
    · rintro ⟨⟨v, hv, rfl⟩, notΩ⟩
      have hvC : Φ v ∈ C := by
        have hv' : Φ v ∈ closure ins := hv
        rw [insClosure] at hv'
        rcases hv' with hv | hv
        · exact absurd ⟨v, hv, rfl⟩ notΩ
        · exact hv
      exact (curveΦ v).mp hvC
    · intro hy
      have yV : y ∈ V := inside hy
      have hC' : Φ ⟨y, yV⟩ ∈ C := (curveΦ ⟨y, yV⟩).mpr hy
      refine ⟨⟨⟨y, yV⟩, ?_, rfl⟩, ?_⟩
      · show Φ ⟨y, yV⟩ ∈ closure ins
        rw [insClosure]; exact Or.inr hC'
      · rintro ⟨w, hw, hwy⟩
        have : w = ⟨y, yV⟩ := Subtype.ext hwy
        rw [this] at hw
        exact Schoenflies.inside_subset_compl hw hC'
  · intro y hy
    have yV : y ∈ V := inside hy
    have hC' : Φ ⟨y, yV⟩ ∈ C := (curveΦ ⟨y, yV⟩).mpr hy
    have near := approx (S := out) ⟨y, yV⟩ (outClosure hC')
    refine closure_mono ?_ near
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨w.2, ?_⟩
    rw [closureΩ]
    rintro ⟨w', hw', hww'⟩
    have : w' = w := Subtype.ext hww'
    rw [this] at hw'
    have hw'' : Φ w ∈ closure ins := hw'
    rw [insClosure] at hw''
    rcases hw'' with hI | hC''
    · exact Set.disjoint_left.mp disjIO hI hw
    · exact Schoenflies.outside_subset_compl hw hC''

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.disk_cut_free_meets_frontier
#print axioms TwoAxisHelicoid.disk_cut_free_simple_subloop
#print axioms TwoAxisHelicoid.disk_cut_free_jordan_domain
