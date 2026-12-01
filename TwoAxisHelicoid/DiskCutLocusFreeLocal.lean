import TwoAxisHelicoid.DiskCutLocusFreeLocalArc
import TwoAxisHelicoid.JordanLocalSides
import TwoAxisHelicoid.NormalIntrinsicBallCovering
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Cut-locus-free intrinsic balls inside an incomplete topological disk with `K ≤ 0`

Proves `disk_cut_locus_free_local`: on any surface `(M, g)` with nonpositive curvature `K ≤ 0`,
if `B_r(p)` lies in an open topological disk `V ≃ₜ ball (0:ℂ) 1` and the closed intrinsic ball
`B̄_R(p)` is compact for some `R ≥ r`, then `framedExpMap g p` is injective on `ball (0:ℂ) r`
(equivalently, `B_r(p)` is a normal intrinsic ball, `disk_cut_locus_free_local_normal_ball`).

In particular, `B_r(p)` avoids the cut locus of `p` **without** assuming geodesic completeness
of `(M, g)` and **without** assuming that the Jordan domain bounded by two minimizing geodesics
stays inside `B̄_R(p)`.

Also provides direct corollaries for:
* open planar charts `V ≃ₜ ℂ` (`disk_cut_locus_free_local_of_plane`);
* closed topological disks `closedBall (0:ℂ) 1 ≃ₜ closure V`
  (`disk_cut_locus_free_local_of_closed_disk`);
* global topological disks `M ≃ₜ ball (0:ℂ) 1` and planes `M ≃ₜ ℂ`
  (`disk_cut_locus_free_local_global_disk`, `disk_cut_locus_free_local_global_plane`);
* compact simply connected surfaces (`disk_cut_locus_free_local_of_compact_simply_connected`).
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Bundle Manifold Complex Filter Metric Topology Real
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-! ### Jordan domains and nested subloops in a topological disk -/

private theorem disk_cut_free_local_loop_jordan {X : Type*} [TopologicalSpace X]
    {V : Set X} (h : V ≃ₜ ball (0:ℂ) 1)
    {ψ : ℝ → X} {s t : ℝ} (hst : s < t) (cont : ContinuousOn ψ (Icc s t))
    (inj : InjOn ψ (Ico s t)) (closes : ψ s = ψ t) (inside : ψ '' Icc s t ⊆ V) :
    ∃ C : Set Schoenflies.Plane, Schoenflies.IsJordanCurve C ∧
      (∀ x : V,
        Complex.orthonormalBasisOneI.repr.toHomeomorph (h x : ℂ) ∈ C ↔ (x : X) ∈ ψ '' Icc s t) ∧
      closure (Schoenflies.inside C) ⊆
        range (fun x : V => Complex.orthonormalBasisOneI.repr.toHomeomorph (h x : ℂ)) := by
  classical
  set e : ℂ ≃ₜ Schoenflies.Plane := Complex.orthonormalBasisOneI.repr.toHomeomorph with he
  set Φ : V → Schoenflies.Plane := fun x => e (h x : ℂ) with hΦ
  have Φopen : IsOpenEmbedding Φ :=
    e.isOpenEmbedding.comp (isOpen_ball.isOpenEmbedding_subtypeVal.comp h.isOpenEmbedding)
  have Φinj : Injective Φ := Φopen.injective
  have Φrange : range Φ = e '' ball (0:ℂ) 1 := by
    ext x
    constructor
    · rintro ⟨v, rfl⟩; exact ⟨h v, (h v).2, rfl⟩
    · rintro ⟨z, hz, rfl⟩; exact ⟨h.symm ⟨z, hz⟩, by simp [hΦ]⟩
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
  have curveΦ (x : V) : Φ x ∈ C ↔ (x : X) ∈ ψ '' Icc s t := by
    constructor
    · rintro ⟨r, -, hfr⟩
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
  set T : Set Schoenflies.Plane := e '' {z : ℂ | 1 < ‖z‖} with hT
  have Tpre : IsPreconnected T :=
    (complex_norm_exterior_isPreconnected zero_le_one).image e e.continuous.continuousOn
  have Tdisj : Disjoint T C := by
    rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ hC'
    obtain ⟨v, hv⟩ := CinRange hC'
    have := e.injective hv
    have small : ‖(h v : ℂ)‖ < 1 := mem_ball_zero_iff.mp (h v).2
    rw [this] at small
    exact lt_irrefl _ (hz.trans small)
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
    rcases IsPreconnected.subset_or_subset insOpen outOpen disjIO cover Tpre with sub | sub
    · exact absurd (sep.isBounded_inside.subset sub) Tunbdd
    · exact sub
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
          have h0 : Tendsto (fun n : ℕ => 1 / ((n:ℝ) + 1)) atTop (𝓝 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          simpa using (tendsto_const_nhds (x := (1:ℝ))).add h0
        have h' := (scal.smul_const (e.symm x)).comp tendsto_id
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
  refine ⟨C, jordan, curveΦ, ?_⟩
  rw [insClosure]
  exact union_subset insRange CinRange

/-- **Jordan domain in a topological disk with compactness and nested subloop domains.**
A simple loop `ψ` inside an open topological disk `V ≃ₜ ball (0:ℂ) 1` bounds an open domain `Ω`
with compact `closure Ω ⊆ V`, `frontier Ω = ψ '' Icc s t`, explicit planar Jordan curve `C`
matching `Ω` and `frontier Ω` through `Φ : V → Schoenflies.Plane`, and such that every simple
subloop `ψ'` inside `closure Ω` bounds a nonempty open Jordan domain `Ω' ⊆ closure Ω` avoiding
`frontier Ω`. -/
theorem disk_cut_free_local_jordan_domain {X : Type*} [TopologicalSpace X] [T2Space X]
    {V : Set X} (openV : IsOpen V) (h : V ≃ₜ ball (0:ℂ) 1)
    {ψ : ℝ → X} {s t : ℝ} (hst : s < t) (cont : ContinuousOn ψ (Icc s t))
    (inj : InjOn ψ (Ico s t)) (closes : ψ s = ψ t) (inside : ψ '' Icc s t ⊆ V) :
    let Φ : V → Schoenflies.Plane :=
      fun x => Complex.orthonormalBasisOneI.repr.toHomeomorph (h x : ℂ)
    ∃ (Ω : Set X) (C : Set Schoenflies.Plane),
      Schoenflies.IsJordanCurve C ∧ IsOpen Ω ∧ Ω.Nonempty ∧ IsCompact (closure Ω) ∧
      closure Ω ⊆ V ∧ frontier Ω = ψ '' Icc s t ∧
      (∀ v : V, Φ v ∈ C ↔ (v : X) ∈ ψ '' Icc s t) ∧
      (∀ v : V, Φ v ∈ Schoenflies.inside C ↔ (v : X) ∈ Ω) ∧
      (∀ (ψ' : ℝ → X) (s' t' : ℝ), s' < t' → ContinuousOn ψ' (Icc s' t') →
        InjOn ψ' (Ico s' t') → ψ' s' = ψ' t' → ψ' '' Icc s' t' ⊆ closure Ω →
        ∃ Ω' : Set X, IsOpen Ω' ∧ Ω'.Nonempty ∧ Ω' ⊆ closure Ω ∧
          frontier Ω' ⊆ ψ' '' Icc s' t' ∧ ∀ y ∈ frontier Ω, y ∉ Ω') := by
  classical
  set e : ℂ ≃ₜ Schoenflies.Plane := Complex.orthonormalBasisOneI.repr.toHomeomorph with he
  set Φ : V → Schoenflies.Plane := fun x => e (h x : ℂ) with hΦ
  have Φopen : IsOpenEmbedding Φ :=
    e.isOpenEmbedding.comp (isOpen_ball.isOpenEmbedding_subtypeVal.comp h.isOpenEmbedding)
  have Φinj : Injective Φ := Φopen.injective
  obtain ⟨C, jordanC, curveΦ, closureRange⟩ :=
    disk_cut_free_local_loop_jordan h hst cont inj closes inside
  have sep := Schoenflies.jordan_curve_theorem jordanC
  set ins := Schoenflies.inside C with hins
  set out := Schoenflies.outside C with hout
  have insOpen : IsOpen ins := sep.isOpen_inside
  have disjIO : Disjoint ins out := Schoenflies.disjoint_inside_outside
  have unionIO : ins ∪ out = Cᶜ := Schoenflies.inside_union_outside C
  have insClosure : closure ins = ins ∪ C := (Schoenflies.IsRegionOf.inside C).closure_eq sep
  have outClosure : C ⊆ closure out := (Schoenflies.IsRegionOf.outside C).subset_closure sep
  have insRange : ins ⊆ range Φ := subset_closure.trans closureRange
  have closureCompact : IsCompact (closure ins) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure sep.isBounded_inside.closure
  set Ω : Set X := Subtype.val '' (Φ ⁻¹' ins) with hΩ
  set K : Set X := Subtype.val '' (Φ ⁻¹' closure ins) with hK
  have ΩOpen : IsOpen Ω :=
    openV.isOpenMap_subtype_val _ (insOpen.preimage Φopen.continuous)
  have KVcompact : IsCompact (Φ ⁻¹' closure ins) :=
    Φopen.isInducing.isCompact_preimage' closureCompact closureRange
  have Kcompact : IsCompact K := KVcompact.image continuous_subtype_val
  have Kclosed : IsClosed K := Kcompact.isClosed
  have ΩK : Ω ⊆ K := image_mono (preimage_mono subset_closure)
  have KV' : K ⊆ V := by rintro _ ⟨v, -, rfl⟩; exact v.2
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
  have Ωne : Ω.Nonempty := by
    obtain ⟨x, hx⟩ := sep.isConnected_inside.nonempty
    obtain ⟨v, rfl⟩ := insRange hx
    exact ⟨(v : X), v, hx, rfl⟩
  have frontΩ : frontier Ω = ψ '' Icc s t := by
    rw [frontier, closureΩ, ΩOpen.interior_eq]
    ext y
    constructor
    · rintro ⟨⟨v, hv, rfl⟩, notΩ⟩
      have hv' : Φ v ∈ closure ins := hv
      rw [insClosure] at hv'
      rcases hv' with h1 | h2
      · exact absurd ⟨v, h1, rfl⟩ notΩ
      · exact (curveΦ v).mp h2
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
  have insMem (v : V) : Φ v ∈ ins ↔ (v : X) ∈ Ω := by
    constructor
    · intro hv; exact ⟨v, hv, rfl⟩
    · rintro ⟨w, hw, hwv⟩
      have : w = v := Subtype.ext hwv
      rwa [← this]
  refine ⟨Ω, C, jordanC, ΩOpen, Ωne, closureΩ ▸ Kcompact, closureΩ ▸ KV', frontΩ, curveΦ, insMem, ?_⟩
  -- Nested Jordan domain for any simple subloop `ψ'` inside `closure Ω`
  intro ψ' s' t' hst' cont' inj' closes' inside'
  have inside'V : ψ' '' Icc s' t' ⊆ V := inside'.trans (closureΩ ▸ KV')
  obtain ⟨C', jordanC', curveΦ', closureRange'⟩ :=
    disk_cut_free_local_loop_jordan h hst' cont' inj' closes' inside'V
  have sep' := Schoenflies.jordan_curve_theorem jordanC'
  set ins' := Schoenflies.inside C' with hins'
  set out' := Schoenflies.outside C' with hout'
  have ins'Open : IsOpen ins' := sep'.isOpen_inside
  have out'Open : IsOpen out' := sep'.isOpen_outside
  have disjIO' : Disjoint ins' out' := Schoenflies.disjoint_inside_outside
  have unionIO' : ins' ∪ out' = (C')ᶜ := Schoenflies.inside_union_outside C'
  have ins'Closure : closure ins' = ins' ∪ C' := (Schoenflies.IsRegionOf.inside C').closure_eq sep'
  have ins'Range : ins' ⊆ range Φ := subset_closure.trans closureRange'
  have C'_sub_cl : C' ⊆ closure ins := by
    intro z hz
    have hzR : z ∈ range Φ := closureRange' (by rw [ins'Closure]; exact Or.inr hz)
    obtain ⟨v, rfl⟩ := hzR
    have hv_mem : (v : X) ∈ closure Ω := inside' ((curveΦ' v).mp hz)
    rw [closureΩ] at hv_mem
    obtain ⟨w, hw, hwv⟩ := hv_mem
    have : w = v := Subtype.ext hwv
    rwa [← this]
  have disj_out_C' : Disjoint out C' := by
    rw [Set.disjoint_left]
    intro z hzOut hzC'
    have hzCl : z ∈ closure ins := C'_sub_cl hzC'
    rw [insClosure] at hzCl
    rcases hzCl with hzIns | hzC
    · exact Set.disjoint_left.mp disjIO hzIns hzOut
    · exact Schoenflies.outside_subset_compl hzOut hzC
  have out_sub_out' : out ⊆ out' := by
    have cover : out ⊆ ins' ∪ out' := by
      rw [unionIO']
      exact fun z hzOut hzC' => Set.disjoint_left.mp disj_out_C' hzOut hzC'
    rcases IsPreconnected.subset_or_subset ins'Open out'Open disjIO' cover
        sep.isConnected_outside.isPreconnected with sub | sub
    · exact absurd (sep'.isBounded_inside.subset sub) sep.not_isBounded_outside
    · exact sub
  have ins'_sub_cl : ins' ⊆ closure ins := by
    intro z hz
    have hnotOut : z ∉ out := fun h => Set.disjoint_left.mp disjIO' hz (out_sub_out' h)
    rw [insClosure]
    by_cases hzC : z ∈ C
    · exact Or.inr hzC
    · have hzIO : z ∈ ins ∪ out := by rw [unionIO]; exact hzC
      exact Or.inl (hzIO.resolve_right hnotOut)
  set Ω' : Set X := Subtype.val '' (Φ ⁻¹' ins') with hΩ'
  set K' : Set X := Subtype.val '' (Φ ⁻¹' closure ins') with hK'
  have Ω'Open : IsOpen Ω' :=
    openV.isOpenMap_subtype_val _ (ins'Open.preimage Φopen.continuous)
  have closure'Compact : IsCompact (closure ins') :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure sep'.isBounded_inside.closure
  have K'compact : IsCompact K' :=
    (Φopen.isInducing.isCompact_preimage' closure'Compact closureRange').image continuous_subtype_val
  have clΩ'_sub : closure Ω' ⊆ K' :=
    closure_minimal (image_mono (preimage_mono subset_closure)) K'compact.isClosed
  refine ⟨Ω', Ω'Open, ?_, ?_, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := sep'.isConnected_inside.nonempty
    obtain ⟨v, rfl⟩ := ins'Range hx
    exact ⟨(v : X), v, hx, rfl⟩
  · rw [closureΩ]
    exact image_mono (preimage_mono ins'_sub_cl)
  · intro y hy
    obtain ⟨hyCl, hyNot⟩ := hy
    rw [Ω'Open.interior_eq] at hyNot
    obtain ⟨v, hv, rfl⟩ := clΩ'_sub hyCl
    have hv' : Φ v ∈ closure ins' := hv
    rw [ins'Closure] at hv'
    rcases hv' with h1 | h2
    · exact absurd ⟨v, h1, rfl⟩ hyNot
    · exact (curveΦ' v).mp h2
  · intro y hyFr hyΩ'
    rw [frontΩ] at hyFr
    obtain ⟨v, hvIns', hvy⟩ := hyΩ'
    have hvC : Φ v ∈ C := (curveΦ v).mpr (hvy.symm ▸ hyFr)
    have hvClOut : Φ v ∈ closure out := outClosure hvC
    obtain ⟨z, hzIns', hzOut⟩ := _root_.mem_closure_iff.mp hvClOut ins' ins'Open hvIns'
    exact Set.disjoint_left.mp disjIO' hzIns' (out_sub_out' hzOut)

/-- **Homeomorphism `V ≃ₜ ball (0:ℂ) 1` from a closed topological disk `closedBall 0 1 ≃ₜ closure V`.** -/
theorem disk_cut_free_local_open_disk_of_closed_disk {X : Type*} [TopologicalSpace X] {V : Set X}
    (D : closedBall (0:ℂ) 1 ≃ₜ closure V)
    (interior : ∀ z : closedBall (0:ℂ) 1, z.1 ∈ ball (0:ℂ) 1 ↔ (D z).1 ∈ V) :
    Nonempty (V ≃ₜ ball (0:ℂ) 1) := by
  let f : V → ball (0:ℂ) 1 := fun v => ⟨(D.symm ⟨v.1, subset_closure v.2⟩).1,
    (interior _).mpr (by rw [D.apply_symm_apply]; exact v.2)⟩
  let g_inv : ball (0:ℂ) 1 → V := fun z =>
    ⟨(D ⟨z.1, ball_subset_closedBall z.2⟩).1, (interior _).mp z.2⟩
  have fg : ∀ z, f (g_inv z) = z := fun z => by
    apply Subtype.ext
    show (D.symm ⟨(D ⟨z.1, ball_subset_closedBall z.2⟩).1, _⟩).1 = z.1
    rw [Subtype.coe_eta, D.symm_apply_apply]
  have gf : ∀ v, g_inv (f v) = v := fun v => by
    apply Subtype.ext
    show (D ⟨(D.symm ⟨v.1, subset_closure v.2⟩).1, _⟩).1 = v.1
    rw [Subtype.coe_eta, D.apply_symm_apply]
  have cf : Continuous f := (continuous_subtype_val.comp
    (D.symm.continuous.comp (continuous_inclusion subset_closure))).subtype_mk _
  have cg : Continuous g_inv := (continuous_subtype_val.comp
    (D.continuous.comp (continuous_inclusion ball_subset_closedBall))).subtype_mk _
  exact ⟨⟨⟨f, g_inv, gf, fg⟩, cf, cg⟩⟩

/-! ### Cut-locus-free theorem on an incomplete topological disk -/

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)] [PreconnectedSpace M]

/-- **Cut-locus-free intrinsic balls inside an incomplete topological disk.**
On a surface `(M, g)` with nonpositive curvature `K ≤ 0`, if `B_r(p)` lies in an open topological
disk `V ≃ₜ ball (0:ℂ) 1` and the closed intrinsic ball `B̄_R(p)` is compact for some `R ≥ r`, then
`framedExpMap g p` is injective on `ball (0:ℂ) r`. -/
theorem disk_cut_locus_free_local (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M)
    {r R : ℝ} (hrR : r ≤ R)
    (compact : IsCompact {x | riemannianEDistOf g p x ≤ ENNReal.ofReal R})
    (nonpositive : ∀ (x : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Z Z) v ≤ 0)
    {V : Set M} (openV : IsOpen V) (hV : V ≃ₜ ball (0:ℂ) 1)
    (insideV : {x | riemannianEDistOf g p x < ENNReal.ofReal r} ⊆ V) :
    InjOn (framedExpMap g p) (ball (0:ℂ) r) := by
  classical
  by_contra notInj
  obtain ⟨a₀, b₀, ha₀r, hb₀r, ha₀b₀, hmeet₀, hmina₀, hminb₀⟩ :=
    disk_cut_free_pair_of_not_injOn g p compact nonpositive hrR notInj
  have hnorm_eq : ‖a₀‖ = ‖b₀‖ := disk_cut_free_min_norm_eq g p hmeet₀ hmina₀ hminb₀
  set ρx : ℝ := ‖a₀‖ with hρx_def
  have hρx_pos : 0 < ρx := by
    by_contra h
    have ha0 : a₀ = 0 := norm_eq_zero.mp (le_antisymm (not_lt.mp h) (norm_nonneg a₀))
    have hb0 : b₀ = 0 := norm_eq_zero.mp (by rw [← hnorm_eq, hρx_def, ha0, norm_zero])
    exact ha₀b₀ (ha0.trans hb0.symm)
  have hρx_r : ρx < r := mem_ball_zero_iff.mp ha₀r
  have hρxR : ρx < R := hρx_r.trans_le hrR
  have hR_pos : 0 < R := hρx_pos.trans hρxR
  have hpolar (z : ℂ) (hz : ‖z‖ = ρx) : ρx • diskCutFreeDir z.arg = z := by
    rw [Complex.real_smul, ← hz]
    exact Complex.norm_mul_exp_arg_mul_I z
  have harg_ne : a₀.arg ≠ b₀.arg := fun heq => by
    apply ha₀b₀
    rw [← hpolar a₀ rfl, ← hpolar b₀ hnorm_eq.symm, heq]
  -- Order the two angles so `-π < α₀ < β₀ ≤ π` (hence `α₀ < β₀ < α₀ + 2π`)
  obtain ⟨α₀, β₀, hα₀_gt, hα₀_le, hα₀β₀, hβ₀α₀, hminα₀, hminβ₀, hmeet⟩ :
      ∃ α₀ β₀ : ℝ, -π < α₀ ∧ α₀ ≤ π ∧ α₀ < β₀ ∧ β₀ < α₀ + 2 * π ∧
        DiskCutFreeMinimizing g p (ρx • diskCutFreeDir α₀) ∧
        DiskCutFreeMinimizing g p (ρx • diskCutFreeDir β₀) ∧
        framedExpMap g p (ρx • diskCutFreeDir α₀) = framedExpMap g p (ρx • diskCutFreeDir β₀) := by
    rcases lt_or_gt_of_ne harg_ne with hlt | hgt
    · refine ⟨a₀.arg, b₀.arg, Complex.neg_pi_lt_arg a₀, Complex.arg_le_pi a₀, hlt, ?_, ?_, ?_, ?_⟩
      · linarith [Complex.neg_pi_lt_arg a₀, Complex.arg_le_pi b₀]
      · rwa [hpolar a₀ rfl]
      · rwa [hpolar b₀ hnorm_eq.symm]
      · rwa [hpolar a₀ rfl, hpolar b₀ hnorm_eq.symm]
    · refine ⟨b₀.arg, a₀.arg, Complex.neg_pi_lt_arg b₀, Complex.arg_le_pi b₀, hgt, ?_, ?_, ?_, ?_⟩
      · linarith [Complex.neg_pi_lt_arg b₀, Complex.arg_le_pi a₀]
      · rwa [hpolar b₀ hnorm_eq.symm]
      · rwa [hpolar a₀ rfl]
      · rw [hpolar b₀ hnorm_eq.symm, hpolar a₀ rfl]; exact hmeet₀.symm
  set a : ℂ := ρx • diskCutFreeDir α₀ with ha_def
  set b : ℂ := ρx • diskCutFreeDir β₀ with hb_def
  have haR : a ∈ ball (0:ℂ) R := by
    rw [ha_def, mem_ball_zero_iff, disk_cut_free_smul_dir_norm hρx_pos.le]; exact hρxR
  have hbR : b ∈ ball (0:ℂ) R := by
    rw [hb_def, mem_ball_zero_iff, disk_cut_free_smul_dir_norm hρx_pos.le]; exact hρxR
  have ha_dom : normalFrame g p a ∈ expDomain g p := disk_cut_free_domain g p compact haR
  have hb_dom : normalFrame g p b ∈ expDomain g p := disk_cut_free_domain g p compact hbR
  have hcloseαβ : |α₀ - β₀| < 2 * π := by
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hα₀β₀)]; linarith
  have hab : a ≠ b := fun e => hα₀β₀.ne (disk_cut_free_smul_dir_inj hρx_pos hcloseαβ e)
  -- Parameterize the geodesic bigon as a simple closed curve `γ` on `[0, 2]` inside `B_r(p) ⊆ V`
  set γ : ℝ → M := fun s =>
    if s ≤ 1 then framedExpMap g p (s • a) else framedExpMap g p ((2 - s) • b) with hγ_def
  have hγ_img : γ '' Icc (0:ℝ) 2 =
      (fun σ : ℝ => framedExpMap g p (σ • a)) '' Icc (0:ℝ) 1 ∪
        (fun σ : ℝ => framedExpMap g p (σ • b)) '' Icc (0:ℝ) 1 := by
    ext y
    constructor
    · rintro ⟨s, hs, rfl⟩
      by_cases hs1 : s ≤ 1
      · left; exact ⟨s, ⟨hs.1, hs1⟩, by simp [hγ_def, hs1]⟩
      · right
        refine ⟨2 - s, ⟨by linarith [hs.2], by linarith⟩, by simp [hγ_def, hs1]⟩
    · rintro (⟨σ, hσ, rfl⟩ | ⟨σ, hσ, rfl⟩)
      · exact ⟨σ, ⟨hσ.1, hσ.2.trans (by norm_num)⟩, by simp [hγ_def, hσ.2]⟩
      · rcases eq_or_lt_of_le hσ.2 with rfl | hσ_lt
        · refine ⟨1, ⟨zero_le_one, by norm_num⟩, ?_⟩
          simp only [hγ_def, le_rfl, ↓reduceIte, one_smul]
          exact hmeet
        · refine ⟨2 - σ, ⟨by linarith [hσ.2], by linarith [hσ.1]⟩, ?_⟩
          have hnot : ¬ (2 - σ ≤ 1) := by linarith
          simp [hγ_def, hnot]
  have hseg_inV (z : ℂ) (hz : z ∈ ball (0:ℂ) r) {σ : ℝ} (hσ : σ ∈ Icc (0:ℝ) 1) :
      framedExpMap g p (σ • z) ∈ V := by
    apply insideV
    have hσz_r : σ • z ∈ ball (0:ℂ) r := smul_mem_centered_ball_of_mem_unit_interval hz hσ
    have hle := disk_cut_free_dist_le g p compact (ball_subset_ball hrR hσz_r)
    have hlt : ‖σ • z‖ < r := mem_ball_zero_iff.mp hσz_r
    exact hle.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (hρx_pos.trans hρx_r)).mpr hlt)
  have hγ_inV : γ '' Icc (0:ℝ) 2 ⊆ V := by
    rw [hγ_img]
    refine union_subset ?_ ?_
    · rintro _ ⟨σ, hσ, rfl⟩
      exact hseg_inV a (by rw [ha_def, mem_ball_zero_iff, disk_cut_free_smul_dir_norm hρx_pos.le]; exact hρx_r) hσ
    · rintro _ ⟨σ, hσ, rfl⟩
      exact hseg_inV b (by rw [hb_def, mem_ball_zero_iff, disk_cut_free_smul_dir_norm hρx_pos.le]; exact hρx_r) hσ
  have hγ_closes : γ 0 = γ 2 := by
    have h2 : ¬ ((2:ℝ) ≤ 1) := by norm_num
    simp [hγ_def, zero_le_one, h2]
  have hγ_cont : ContinuousOn γ (Icc (0:ℝ) 2) := by
    have hcont1 : ContinuousOn (fun s : ℝ => framedExpMap g p (s • a)) (Icc (0:ℝ) 1) := fun s hs =>
      ((disk_cut_free_continuousAt g p compact (smul_mem_centered_ball_of_mem_unit_interval haR hs)).comp
        (f := fun s : ℝ => s • a) (continuous_id.smul continuous_const).continuousAt).continuousWithinAt
    have hcont2 : ContinuousOn (fun s : ℝ => framedExpMap g p ((2 - s) • b)) (Icc (1:ℝ) 2) := fun s hs =>
      ((disk_cut_free_continuousAt g p compact
        (smul_mem_centered_ball_of_mem_unit_interval hbR ⟨by linarith [hs.2], by linarith [hs.1]⟩)).comp
        (f := fun s : ℝ => (2 - s) • b)
        ((continuous_const.sub continuous_id).smul continuous_const).continuousAt).continuousWithinAt
    have hγ_eq1 : EqOn γ (fun s : ℝ => framedExpMap g p (s • a)) (Icc (0:ℝ) 1) := fun s hs => by
      simp [hγ_def, hs.2]
    have hγ_eq2 : EqOn γ (fun s : ℝ => framedExpMap g p ((2 - s) • b)) (Icc (1:ℝ) 2) := fun s hs => by
      rcases eq_or_lt_of_le hs.1 with rfl | hgt
      · simp only [hγ_def, le_rfl, ↓reduceIte]; norm_num; exact hmeet
      · simp [hγ_def, not_le.mpr hgt]
    have h1 : ContinuousOn γ (Icc (0:ℝ) 1) := hcont1.congr hγ_eq1
    have h2 : ContinuousOn γ (Icc (1:ℝ) 2) := hcont2.congr hγ_eq2
    have hunion : Icc (0:ℝ) 2 = Icc (0:ℝ) 1 ∪ Icc (1:ℝ) 2 := (Icc_union_Icc_eq_Icc zero_le_one (by norm_num)).symm
    rw [hunion]
    exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
  have hγ_inj : InjOn γ (Ico (0:ℝ) 2) := by
    have hdist (s : ℝ) (hs : s ∈ Ico (0:ℝ) 2) :
        riemannianEDistOf g p (γ s) = ENNReal.ofReal ((if s ≤ 1 then s else 2 - s) * ρx) := by
      by_cases hs1 : s ≤ 1
      · simp only [hγ_def, hs1, ↓reduceIte]
        have hm := disk_cut_free_local_min_smul g p ha_dom hminα₀ ⟨hs.1, hs1⟩
        unfold DiskCutFreeMinimizing at hm
        rw [hm, ha_def, smul_smul, disk_cut_free_smul_dir_norm (mul_nonneg hs.1 hρx_pos.le)]
      · simp only [hγ_def, hs1, ↓reduceIte]
        have h2s : 2 - s ∈ Icc (0:ℝ) 1 := ⟨by linarith [hs.2], by linarith⟩
        have hm := disk_cut_free_local_min_smul g p hb_dom hminβ₀ h2s
        unfold DiskCutFreeMinimizing at hm
        rw [hm, hb_def, smul_smul, disk_cut_free_smul_dir_norm (mul_nonneg h2s.1 hρx_pos.le)]
    have hcross (s₁ s₂ : ℝ) (hs₁ : s₁ ∈ Ico (0:ℝ) 2) (hs₂ : s₂ ∈ Ico (0:ℝ) 2)
        (h1 : s₁ ≤ 1) (h2 : ¬ s₂ ≤ 1) (heq : γ s₁ = γ s₂) : False := by
      have hd1 := hdist s₁ hs₁
      have hd2 := hdist s₂ hs₂
      simp only [h1, ↓reduceIte] at hd1
      simp only [h2, ↓reduceIte, ← heq, hd1] at hd2
      have hprod := (ENNReal.ofReal_eq_ofReal_iff (mul_nonneg hs₁.1 hρx_pos.le)
        (mul_nonneg (by linarith [hs₂.2]) hρx_pos.le)).mp hd2
      have hs1_eq : s₁ = 2 - s₂ := mul_right_cancel₀ hρx_pos.ne' hprod
      have hs1_pos : 0 < s₁ := by linarith [hs₂.2]
      have hs1_lt1 : s₁ < 1 := by linarith
      have hsame_s : framedExpMap g p (s₁ • a) = framedExpMap g p (s₁ • b) := by
        simp only [hγ_def, h1, h2, ↓reduceIte, ← hs1_eq] at heq
        exact heq
      have hne_s : s₁ • a ≠ s₁ • b := fun e => hab (smul_right_injective ℂ hs1_pos.ne' e)
      have key := disk_cut_free_local_not_min_of_gt g p nonpositive
        (disk_cut_free_local_smul_mem g p ha_dom ⟨hs1_pos.le, hs1_lt1.le⟩)
        (disk_cut_free_local_smul_mem g p hb_dom ⟨hs1_pos.le, hs1_lt1.le⟩)
        hne_s hsame_s
        (disk_cut_free_local_min_smul g p ha_dom hminα₀ ⟨hs1_pos.le, hs1_lt1.le⟩)
        (disk_cut_free_local_min_smul g p hb_dom hminβ₀ ⟨hs1_pos.le, hs1_lt1.le⟩)
        (t := 1 / s₁) ((one_lt_div hs1_pos).mpr hs1_lt1) (by
          rw [smul_smul, one_div, inv_mul_cancel₀ hs1_pos.ne', one_smul]; exact ha_dom)
      rw [smul_smul, one_div, inv_mul_cancel₀ hs1_pos.ne', one_smul] at key
      exact key hminα₀
    intro s₁ hs₁ s₂ hs₂ heq
    by_cases h1 : s₁ ≤ 1 <;> by_cases h2 : s₂ ≤ 1
    · have hd1 := hdist s₁ hs₁; simp only [h1, ↓reduceIte] at hd1
      have hd2 := hdist s₂ hs₂; simp only [h2, ↓reduceIte, ← heq, hd1] at hd2
      exact mul_right_cancel₀ hρx_pos.ne'
        ((ENNReal.ofReal_eq_ofReal_iff (mul_nonneg hs₁.1 hρx_pos.le)
          (mul_nonneg hs₂.1 hρx_pos.le)).mp hd2)
    · exact (hcross s₁ s₂ hs₁ hs₂ h1 h2 heq).elim
    · exact (hcross s₂ s₁ hs₂ hs₁ h2 h1 heq.symm).elim
    · have hd1 := hdist s₁ hs₁; simp only [h1, ↓reduceIte] at hd1
      have hd2 := hdist s₂ hs₂; simp only [h2, ↓reduceIte, ← heq, hd1] at hd2
      have hprod := (ENNReal.ofReal_eq_ofReal_iff
        (mul_nonneg (by linarith [hs₁.2]) hρx_pos.le)
        (mul_nonneg (by linarith [hs₂.2]) hρx_pos.le)).mp hd2
      have : 2 - s₁ = 2 - s₂ := mul_right_cancel₀ hρx_pos.ne' hprod
      linarith
  -- Construct the Jordan domain `Ω` bounded by the bigon `γ`
  set e : ℂ ≃ₜ Schoenflies.Plane := Complex.orthonormalBasisOneI.repr.toHomeomorph with he_def
  set Φ : V → Schoenflies.Plane := fun x => e (hV x : ℂ) with hΦ_def
  have Φopen : IsOpenEmbedding Φ :=
    e.isOpenEmbedding.comp (isOpen_ball.isOpenEmbedding_subtypeVal.comp hV.isOpenEmbedding)
  obtain ⟨Ω, C, jordanC, openΩ, -, compactΩ, -, frontΩ, curveΦ, insMem, nested⟩ :=
    disk_cut_free_local_jordan_domain openV hV (by norm_num : (0:ℝ) < 2) hγ_cont hγ_inj hγ_closes hγ_inV
  have sep := Schoenflies.jordan_curve_theorem jordanC
  have hedge : ∀ y ∈ frontier Ω, ∃ σ ∈ Icc (0:ℝ) 1,
      y = framedExpMap g p (σ • a) ∨ y = framedExpMap g p (σ • b) := by
    intro y hy
    rw [frontΩ, hγ_img] at hy
    rcases hy with ⟨σ, hσ, rfl⟩ | ⟨σ, hσ, rfl⟩
    · exact ⟨σ, hσ, Or.inl rfl⟩
    · exact ⟨σ, hσ, Or.inr rfl⟩
  have hfront_mem : ∀ σ ∈ Icc (0:ℝ) 1,
      framedExpMap g p (σ • a) ∈ frontier Ω ∧ framedExpMap g p (σ • b) ∈ frontier Ω := by
    intro σ hσ
    rw [frontΩ, hγ_img]
    exact ⟨Or.inl ⟨σ, hσ, rfl⟩, Or.inr ⟨σ, hσ, rfl⟩⟩
  have hp_fr : p ∈ frontier Ω := by
    have h := (hfront_mem 0 ⟨le_rfl, zero_le_one⟩).1
    rwa [zero_smul, disk_cut_free_exp_zero] at h
  have hp_V : p ∈ V := hγ_inV (frontΩ ▸ hp_fr)
  -- Show one of the two open angular sectors at `p` enters `Ω`, via `jordan_local_sides_meet_inside`
  obtain ⟨ε₁, hε₁_pos, hε₁R, hε₁_inj, hε₁_min⟩ :=
    disk_cut_free_small_min g p compact nonpositive hR_pos
  set ε : ℝ := min ε₁ (ρx / 2) with hε_def
  have hε_pos : 0 < ε := lt_min hε₁_pos (by linarith)
  have hε_le_ε₁ : ε ≤ ε₁ := min_le_left _ _
  have hε_lt_ρx : ε < ρx := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hε_lt_r : ε < r := hε_lt_ρx.trans hρx_r
  have hε_le_R : ε ≤ R := hε_le_ε₁.trans hε₁R
  have hball_inj : InjOn (framedExpMap g p) (ball (0:ℂ) ε) :=
    hε₁_inj.mono (ball_subset_ball hε_le_ε₁)
  have hball_min (z : ℂ) (hz : z ∈ ball (0:ℂ) ε) : DiskCutFreeMinimizing g p z :=
    hε₁_min z (ball_subset_ball hε_le_ε₁ hz)
  have hball_inV (z : ℂ) (hz : z ∈ ball (0:ℂ) ε) : framedExpMap g p z ∈ V := by
    apply insideV
    change riemannianEDistOf g p (framedExpMap g p z) < ENNReal.ofReal r
    have hm := hball_min z hz
    unfold DiskCutFreeMinimizing at hm
    rw [hm]
    exact (ENNReal.ofReal_lt_ofReal_iff (hρx_pos.trans hρx_r)).mpr
      ((mem_ball_zero_iff.mp hz).trans hε_lt_r)
  have hW_open : IsOpen (framedExpMap g p '' ball (0:ℂ) ε) := by
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨z, hz, rfl⟩
    have hld := disk_cut_free_local_diffeo g p compact nonpositive
      ⟨z, ball_subset_ball hε_le_R hz⟩
    set L := hld.localInverse
    have hpre : L ⁻¹' ball (0:ℂ) ε ∩ L.source ∈ 𝓝 (framedExpMap g p z) := by
      refine Filter.inter_mem ?_ (L.open_source.mem_nhds hld.localInverse_mem_source)
      have hcont : ContinuousAt L (framedExpMap g p z) :=
        (hld.mdifferentiableAt_localInverse (by simp)).continuousAt
      exact hcont.preimage_mem_nhds (by
        show ball (0:ℂ) ε ∈ 𝓝 (L (framedExpMap g p z))
        rw [hld.localInverse_left_inv hld.localInverse_mem_target]
        exact isOpen_ball.mem_nhds hz)
    refine Filter.mem_of_superset hpre ?_
    rintro w ⟨hwB, hwS⟩
    exact ⟨L w, hwB, hld.localInverse_right_inv hwS⟩
  set U : Set Schoenflies.Plane :=
    Φ '' (Subtype.val ⁻¹' (framedExpMap g p '' ball (0:ℂ) ε)) with hU_def
  have hU_open : IsOpen U :=
    Φopen.isOpenMap _ (hW_open.preimage continuous_subtype_val)
  have hU_nhds : U ∈ 𝓝 (Φ ⟨p, hp_V⟩) :=
    hU_open.mem_nhds ⟨⟨p, hp_V⟩, ⟨0, mem_ball_self hε_pos, disk_cut_free_exp_zero g p⟩, rfl⟩
  -- Define the two open sectors in `ball (0:ℂ) ε` and their images `A`, `B` in `Schoenflies.Plane`
  set S₁ : Set ℂ :=
    (fun q : ℝ × ℝ => q.1 • diskCutFreeDir q.2) '' (Ioo (0:ℝ) ε ×ˢ Ioo α₀ β₀) with hS₁_def
  set S₂ : Set ℂ :=
    (fun q : ℝ × ℝ => q.1 • diskCutFreeDir q.2) '' (Ioo (0:ℝ) ε ×ˢ Ioo β₀ (α₀ + 2 * π)) with hS₂_def
  have hS₁_sub : S₁ ⊆ ball (0:ℂ) ε := by
    rintro _ ⟨⟨t, θ⟩, ⟨ht, -⟩, rfl⟩
    rw [mem_ball_zero_iff, disk_cut_free_smul_dir_norm ht.1.le]; exact ht.2
  have hS₂_sub : S₂ ⊆ ball (0:ℂ) ε := by
    rintro _ ⟨⟨t, θ⟩, ⟨ht, -⟩, rfl⟩
    rw [mem_ball_zero_iff, disk_cut_free_smul_dir_norm ht.1.le]; exact ht.2
  have hpolarCont : Continuous fun q : ℝ × ℝ => q.1 • diskCutFreeDir q.2 :=
    continuous_fst.smul (disk_cut_free_dir_continuous.comp continuous_snd)
  have hS₁_pre : IsPreconnected S₁ :=
    (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ hpolarCont.continuousOn
  have hS₂_pre : IsPreconnected S₂ :=
    (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ hpolarCont.continuousOn
  set A : Set Schoenflies.Plane :=
    Φ '' (Subtype.val ⁻¹' (framedExpMap g p '' S₁)) with hA_def
  set B : Set Schoenflies.Plane :=
    Φ '' (Subtype.val ⁻¹' (framedExpMap g p '' S₂)) with hB_def
  have hΦE_cont (S : Set ℂ) (hS : S ⊆ ball (0:ℂ) ε) :
      IsPreconnected S → IsPreconnected (Φ '' (Subtype.val ⁻¹' (framedExpMap g p '' S))) := by
    intro hpre
    let F : ℂ → Schoenflies.Plane := fun z =>
      if hz : z ∈ ball (0:ℂ) ε then Φ ⟨framedExpMap g p z, hball_inV z hz⟩ else 0
    have hF_img : Φ '' (Subtype.val ⁻¹' (framedExpMap g p '' S)) = F '' S := by
      ext w
      constructor
      · rintro ⟨v, ⟨z, hzS, hzv⟩, rfl⟩
        refine ⟨z, hzS, ?_⟩
        simp only [F, hS hzS, ↓reduceDIte]
        congr 1; exact Subtype.ext hzv
      · rintro ⟨z, hzS, rfl⟩
        simp only [F, hS hzS, ↓reduceDIte]
        exact ⟨⟨framedExpMap g p z, hball_inV z (hS hzS)⟩, ⟨z, hzS, rfl⟩, rfl⟩
    rw [hF_img]
    refine hpre.image F fun z hzS => ?_
    have hzε : z ∈ ball (0:ℂ) ε := hS hzS
    have hE_ball : Continuous fun u : ball (0:ℂ) ε => framedExpMap g p u.1 :=
      ((disk_cut_free_continuousOn g p compact).mono (ball_subset_ball hε_le_R)).comp_continuous
        continuous_subtype_val fun u => u.2
    have hG_cont : Continuous fun u : ball (0:ℂ) ε =>
        Φ ⟨framedExpMap g p u.1, hball_inV u.1 u.2⟩ :=
      Φopen.continuous.comp (hE_ball.subtype_mk _)
    have hF_contAt : ContinuousAt F z := by
      have hG := hG_cont.continuousAt (x := ⟨z, hzε⟩)
      rw [Metric.continuousAt_iff] at hG ⊢
      intro δ hδ
      obtain ⟨η, hη_pos, hη⟩ := hG δ hδ
      obtain ⟨η', hη'_pos, hη'⟩ := Metric.mem_nhds_iff.mp (isOpen_ball.mem_nhds hzε)
      refine ⟨min η η', lt_min hη_pos hη'_pos, fun u hu => ?_⟩
      have huε : u ∈ ball (0:ℂ) ε := hη' (lt_of_lt_of_le hu (min_le_right _ _))
      have hdist : dist (⟨u, huε⟩ : ball (0:ℂ) ε) ⟨z, hzε⟩ < η :=
        lt_of_lt_of_le hu (min_le_left _ _)
      simpa only [F, huε, hzε, ↓reduceDIte] using hη hdist
    exact hF_contAt.continuousWithinAt
  have hA_pre : IsPreconnected A := hΦE_cont S₁ hS₁_sub hS₁_pre
  have hB_pre : IsPreconnected B := hΦE_cont S₂ hS₂_sub hS₂_pre
  -- Check that a point `z ∈ ball 0 ε` mapping onto `γ '' Icc 0 2` must lie on the rays `α₀` or `β₀`
  have hoff_ray (z : ℂ) (hz : z ∈ ball (0:ℂ) ε)
      (hnoA : ∀ σ ∈ Icc (0:ℝ) 1, z ≠ σ • a) (hnoB : ∀ σ ∈ Icc (0:ℝ) 1, z ≠ σ • b) :
      Φ ⟨framedExpMap g p z, hball_inV z hz⟩ ∉ C := by
    intro hC
    have hmem : framedExpMap g p z ∈ γ '' Icc (0:ℝ) 2 := (curveΦ _).mp hC
    rw [hγ_img] at hmem
    rcases hmem with ⟨σ, hσ, hEq⟩ | ⟨σ, hσ, hEq⟩
    · have hσa_min := disk_cut_free_local_min_smul g p ha_dom hminα₀ hσ
      have hnorm := disk_cut_free_min_norm_eq g p hEq hσa_min (hball_min z hz)
      have hσa_ε : σ • a ∈ ball (0:ℂ) ε := by
        rw [mem_ball_zero_iff, hnorm]; exact mem_ball_zero_iff.mp hz
      exact hnoA σ hσ (hball_inj hz hσa_ε hEq.symm)
    · have hσb_min := disk_cut_free_local_min_smul g p hb_dom hminβ₀ hσ
      have hnorm := disk_cut_free_min_norm_eq g p hEq hσb_min (hball_min z hz)
      have hσb_ε : σ • b ∈ ball (0:ℂ) ε := by
        rw [mem_ball_zero_iff, hnorm]; exact mem_ball_zero_iff.mp hz
      exact hnoB σ hσ (hball_inj hz hσb_ε hEq.symm)
  have hA_off : A ⊆ Cᶜ := by
    rintro _ ⟨v, ⟨z, ⟨⟨t, θ⟩, ⟨ht, hθ⟩, rfl⟩, hzv⟩, rfl⟩
    have hv_eq : v = ⟨framedExpMap g p (t • diskCutFreeDir θ),
        hball_inV _ (hS₁_sub ⟨⟨t, θ⟩, ⟨ht, hθ⟩, rfl⟩)⟩ := Subtype.ext hzv.symm
    rw [hv_eq]
    refine hoff_ray _ (hS₁_sub ⟨⟨t, θ⟩, ⟨ht, hθ⟩, rfl⟩) ?_ ?_
    · intro σ hσ heq
      have hnorm := congrArg norm heq
      rw [disk_cut_free_smul_dir_norm ht.1.le, ha_def, smul_smul,
        disk_cut_free_smul_dir_norm (mul_nonneg hσ.1 hρx_pos.le)] at hnorm
      rw [ha_def, smul_smul, ← hnorm] at heq
      exact hθ.1.ne' (disk_cut_free_smul_dir_inj ht.1
        (by rw [abs_of_pos (sub_pos.mpr hθ.1)]; linarith [hθ.2]) heq)
    · intro σ hσ heq
      have hnorm := congrArg norm heq
      rw [disk_cut_free_smul_dir_norm ht.1.le, hb_def, smul_smul,
        disk_cut_free_smul_dir_norm (mul_nonneg hσ.1 hρx_pos.le)] at hnorm
      rw [hb_def, smul_smul, ← hnorm] at heq
      exact hθ.2.ne (disk_cut_free_smul_dir_inj ht.1
        (by rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hθ.2)]; linarith [hθ.1]) heq)
  have hB_off : B ⊆ Cᶜ := by
    rintro _ ⟨v, ⟨z, ⟨⟨t, θ⟩, ⟨ht, hθ⟩, rfl⟩, hzv⟩, rfl⟩
    have hv_eq : v = ⟨framedExpMap g p (t • diskCutFreeDir θ),
        hball_inV _ (hS₂_sub ⟨⟨t, θ⟩, ⟨ht, hθ⟩, rfl⟩)⟩ := Subtype.ext hzv.symm
    rw [hv_eq]
    refine hoff_ray _ (hS₂_sub ⟨⟨t, θ⟩, ⟨ht, hθ⟩, rfl⟩) ?_ ?_
    · intro σ hσ heq
      have hnorm := congrArg norm heq
      rw [disk_cut_free_smul_dir_norm ht.1.le, ha_def, smul_smul,
        disk_cut_free_smul_dir_norm (mul_nonneg hσ.1 hρx_pos.le)] at hnorm
      rw [ha_def, smul_smul, ← hnorm] at heq
      have hdir : diskCutFreeDir α₀ = diskCutFreeDir (α₀ + 2 * π) := by
        unfold diskCutFreeDir
        push_cast
        rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      rw [hdir] at heq
      exact hθ.2.ne (disk_cut_free_smul_dir_inj ht.1
        (by rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hθ.2)]; linarith [hθ.1]) heq)
    · intro σ hσ heq
      have hnorm := congrArg norm heq
      rw [disk_cut_free_smul_dir_norm ht.1.le, hb_def, smul_smul,
        disk_cut_free_smul_dir_norm (mul_nonneg hσ.1 hρx_pos.le)] at hnorm
      rw [hb_def, smul_smul, ← hnorm] at heq
      exact hθ.1.ne' (disk_cut_free_smul_dir_inj ht.1
        (by rw [abs_of_pos (sub_pos.mpr hθ.1)]; linarith [hθ.2]) heq)
  have hU_cover : U \ C ⊆ A ∪ B := by
    rintro x ⟨⟨v, ⟨z, hzε, hzv⟩, rfl⟩, hxNotC⟩
    have hz_ne : z ≠ 0 := by
      intro hz0
      apply hxNotC
      rw [curveΦ, ← hzv, hz0, disk_cut_free_exp_zero]
      exact frontΩ ▸ hp_fr
    have ht_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
    have ht_lt : ‖z‖ < ε := mem_ball_zero_iff.mp hzε
    set θ' : ℝ := if α₀ ≤ z.arg then z.arg else z.arg + 2 * π with hθ'_def
    have hα₀_le_θ' : α₀ ≤ θ' := by
      by_cases h : α₀ ≤ z.arg
      · simp only [hθ'_def, h, ↓reduceIte]
      · simp only [hθ'_def, h, ↓reduceIte]; linarith [Complex.neg_pi_lt_arg z]
    have hθ'_lt : θ' < α₀ + 2 * π := by
      by_cases h : α₀ ≤ z.arg
      · simp only [hθ'_def, h, ↓reduceIte]; linarith [Complex.arg_le_pi z]
      · simp only [hθ'_def, h, ↓reduceIte]; linarith
    have hz_eq : ‖z‖ • diskCutFreeDir θ' = z := by
      have hdir : diskCutFreeDir θ' = diskCutFreeDir z.arg := by
        by_cases h : α₀ ≤ z.arg
        · simp only [hθ'_def, h, ↓reduceIte]
        · simp only [hθ'_def, h, ↓reduceIte]
          unfold diskCutFreeDir
          push_cast
          rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      rw [hdir, Complex.real_smul]
      exact Complex.norm_mul_exp_arg_mul_I z
    have hθ'_ne_α₀ : θ' ≠ α₀ := by
      intro heq
      apply hxNotC
      rw [curveΦ, ← hzv, ← hz_eq, heq]
      have hfrac : ‖z‖ / ρx ∈ Icc (0:ℝ) 1 :=
        ⟨div_nonneg ht_pos.le hρx_pos.le, (div_le_one hρx_pos).mpr (ht_lt.trans hε_lt_ρx).le⟩
      have hsc : (‖z‖ / ρx) • a = ‖z‖ • diskCutFreeDir α₀ := by
        rw [ha_def, smul_smul, div_mul_cancel₀ _ hρx_pos.ne']
      rw [← hsc]
      exact frontΩ ▸ (hfront_mem (‖z‖ / ρx) hfrac).1
    have hθ'_ne_β₀ : θ' ≠ β₀ := by
      intro heq
      apply hxNotC
      rw [curveΦ, ← hzv, ← hz_eq, heq]
      have hfrac : ‖z‖ / ρx ∈ Icc (0:ℝ) 1 :=
        ⟨div_nonneg ht_pos.le hρx_pos.le, (div_le_one hρx_pos).mpr (ht_lt.trans hε_lt_ρx).le⟩
      have hsc : (‖z‖ / ρx) • b = ‖z‖ • diskCutFreeDir β₀ := by
        rw [hb_def, smul_smul, div_mul_cancel₀ _ hρx_pos.ne']
      rw [← hsc]
      exact frontΩ ▸ (hfront_mem (‖z‖ / ρx) hfrac).2
    have hα₀_lt_θ' : α₀ < θ' := lt_of_le_of_ne hα₀_le_θ' hθ'_ne_α₀.symm
    rcases lt_or_gt_of_ne hθ'_ne_β₀ with hlt | hgt
    · left
      exact ⟨v, ⟨z, ⟨⟨‖z‖, θ'⟩, ⟨⟨ht_pos, ht_lt⟩, ⟨hα₀_lt_θ', hlt⟩⟩, hz_eq⟩, hzv⟩, rfl⟩
    · right
      exact ⟨v, ⟨z, ⟨⟨‖z‖, θ'⟩, ⟨⟨ht_pos, ht_lt⟩, ⟨hgt, hθ'_lt⟩⟩, hz_eq⟩, hzv⟩, rfl⟩
  -- Pick one witness point from each open sector and apply `jordan_local_sides_meet_inside`
  set θ₁ : ℝ := (α₀ + β₀) / 2 with hθ₁_def
  set θ₂ : ℝ := (β₀ + (α₀ + 2 * π)) / 2 with hθ₂_def
  have hθ₁ : θ₁ ∈ Ioo α₀ β₀ := ⟨by linarith [hθ₁_def, hα₀β₀], by linarith [hθ₁_def, hα₀β₀]⟩
  have hθ₂ : θ₂ ∈ Ioo β₀ (α₀ + 2 * π) := ⟨by linarith [hθ₂_def, hβ₀α₀], by linarith [hθ₂_def, hβ₀α₀]⟩
  have ht_half : ε / 2 ∈ Ioo (0:ℝ) ε := ⟨by linarith, by linarith⟩
  have hz₁_S₁ : (ε / 2) • diskCutFreeDir θ₁ ∈ S₁ := ⟨⟨ε / 2, θ₁⟩, ⟨ht_half, hθ₁⟩, rfl⟩
  have hz₂_S₂ : (ε / 2) • diskCutFreeDir θ₂ ∈ S₂ := ⟨⟨ε / 2, θ₂⟩, ⟨ht_half, hθ₂⟩, rfl⟩
  set pa : Schoenflies.Plane := Φ ⟨framedExpMap g p ((ε / 2) • diskCutFreeDir θ₁),
    hball_inV _ (hS₁_sub hz₁_S₁)⟩
  set pb : Schoenflies.Plane := Φ ⟨framedExpMap g p ((ε / 2) • diskCutFreeDir θ₂),
    hball_inV _ (hS₂_sub hz₂_S₂)⟩
  have hpa_A : pa ∈ A := ⟨_, ⟨_, hz₁_S₁, rfl⟩, rfl⟩
  have hpb_B : pb ∈ B := ⟨_, ⟨_, hz₂_S₂, rfl⟩, rfl⟩
  have hp_onC : Φ ⟨p, hp_V⟩ ∈ C := (curveΦ ⟨p, hp_V⟩).mpr (frontΩ ▸ hp_fr)
  have hside := jordan_local_sides_meet_inside jordanC hp_onC hU_nhds hU_cover
    hA_pre hB_pre hA_off hB_off hpa_A hpb_B
  have hdir_shift : diskCutFreeDir (α₀ + 2 * π) = diskCutFreeDir α₀ := by
    unfold diskCutFreeDir
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  rcases hside with hA_in | hB_in
  · have hA_sub : A ⊆ Schoenflies.inside C :=
      hA_pre.subset_left_of_subset_union sep.isOpen_inside sep.isOpen_outside
        Schoenflies.disjoint_inside_outside (by rw [Schoenflies.inside_union_outside]; exact hA_off)
        ⟨pa, hpa_A, hA_in⟩
    have hsector : ∃ ε' > 0, ∀ θ ∈ Ioo α₀ β₀, ∀ t ∈ Ioo (0:ℝ) ε',
        framedExpMap g p (t • diskCutFreeDir θ) ∈ Ω := by
      refine ⟨ε, hε_pos, fun θ hθ t ht => ?_⟩
      have hzS : t • diskCutFreeDir θ ∈ S₁ := ⟨⟨t, θ⟩, ⟨ht, hθ⟩, rfl⟩
      have hmemA : Φ ⟨framedExpMap g p (t • diskCutFreeDir θ), hball_inV _ (hS₁_sub hzS)⟩ ∈ A :=
        ⟨_, ⟨_, hzS, rfl⟩, rfl⟩
      exact (insMem _).mp (hA_sub hmemA)
    exact disk_cut_free_local_arc_contradiction g p compact nonpositive hρx_pos hρxR hα₀β₀ hβ₀α₀
      hminα₀ hminβ₀ hmeet openΩ compactΩ hedge hfront_mem hsector
      (fun ψ' s' t' hst' cont' inj' closes' inside' => by
        obtain ⟨Ω', openΩ', neΩ', subΩ', frontΩ', avoids⟩ :=
          nested ψ' s' t' hst' cont' inj' closes' inside'
        exact ⟨Ω', openΩ', neΩ', subΩ', frontΩ', avoids p hp_fr⟩)
  · have hB_sub : B ⊆ Schoenflies.inside C :=
      hB_pre.subset_left_of_subset_union sep.isOpen_inside sep.isOpen_outside
        Schoenflies.disjoint_inside_outside (by rw [Schoenflies.inside_union_outside]; exact hB_off)
        ⟨pb, hpb_B, hB_in⟩
    have hsector : ∃ ε' > 0, ∀ θ ∈ Ioo β₀ (α₀ + 2 * π), ∀ t ∈ Ioo (0:ℝ) ε',
        framedExpMap g p (t • diskCutFreeDir θ) ∈ Ω := by
      refine ⟨ε, hε_pos, fun θ hθ t ht => ?_⟩
      have hzS : t • diskCutFreeDir θ ∈ S₂ := ⟨⟨t, θ⟩, ⟨ht, hθ⟩, rfl⟩
      have hmemB : Φ ⟨framedExpMap g p (t • diskCutFreeDir θ), hball_inV _ (hS₂_sub hzS)⟩ ∈ B :=
        ⟨_, ⟨_, hzS, rfl⟩, rfl⟩
      exact (insMem _).mp (hB_sub hmemB)
    exact disk_cut_free_local_arc_contradiction g p compact nonpositive hρx_pos hρxR hβ₀α₀
      (by linarith : α₀ + 2 * π < β₀ + 2 * π) hminβ₀
      (by rw [hdir_shift]; exact hminα₀)
      (by rw [hdir_shift]; exact hmeet.symm)
      openΩ compactΩ
      (fun y hy => by
        obtain ⟨σ, hσ, h1 | h2⟩ := hedge y hy
        · exact ⟨σ, hσ, Or.inr (by rw [hdir_shift]; exact h1)⟩
        · exact ⟨σ, hσ, Or.inl h2⟩)
      (fun σ hσ => ⟨(hfront_mem σ hσ).2, by rw [hdir_shift]; exact (hfront_mem σ hσ).1⟩)
      hsector
      (fun ψ' s' t' hst' cont' inj' closes' inside' => by
        obtain ⟨Ω', openΩ', neΩ', subΩ', frontΩ', avoids⟩ :=
          nested ψ' s' t' hst' cont' inj' closes' inside'
        exact ⟨Ω', openΩ', neΩ', subΩ', frontΩ', avoids p hp_fr⟩)

/-! ### Normal intrinsic ball and topological-disk corollaries -/

/-- **Normal intrinsic ball inside an incomplete topological disk** (for CM II Lemma 2.15 (B)). -/
theorem disk_cut_locus_free_local_normal_ball (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M)
    {r R : ℝ} (hrR : r ≤ R)
    (compact : IsCompact {x | riemannianEDistOf g p x ≤ ENNReal.ofReal R})
    (nonpositive : ∀ (x : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Z Z) v ≤ 0)
    {V : Set M} (openV : IsOpen V) (hV : V ≃ₜ ball (0:ℂ) 1)
    (insideV : {x | riemannianEDistOf g p x < ENNReal.ofReal r} ⊆ V) :
    IsNormalIntrinsicBall g p r :=
  normal_intrinsic_ball_of_injOn g p compact nonpositive hrR
    (disk_cut_locus_free_local g p hrR compact nonpositive openV hV insideV)

/-- **Cut-locus-free intrinsic ball inside an open planar chart `V ≃ₜ ℂ`.** -/
theorem disk_cut_locus_free_local_of_plane (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M)
    {r R : ℝ} (hrR : r ≤ R)
    (compact : IsCompact {x | riemannianEDistOf g p x ≤ ENNReal.ofReal R})
    (nonpositive : ∀ (x : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Z Z) v ≤ 0)
    {V : Set M} (openV : IsOpen V) (hV : V ≃ₜ ℂ)
    (insideV : {x | riemannianEDistOf g p x < ENNReal.ofReal r} ⊆ V) :
    InjOn (framedExpMap g p) (ball (0:ℂ) r) :=
  disk_cut_locus_free_local g p hrR compact nonpositive openV (hV.trans Homeomorph.unitBall) insideV

/-- **Cut-locus-free intrinsic ball inside a closed topological disk
`D : closedBall (0:ℂ) 1 ≃ₜ closure V`.** -/
theorem disk_cut_locus_free_local_of_closed_disk (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M)
    {r R : ℝ} (hrR : r ≤ R)
    (compact : IsCompact {x | riemannianEDistOf g p x ≤ ENNReal.ofReal R})
    (nonpositive : ∀ (x : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Z Z) v ≤ 0)
    {V : Set M} (openV : IsOpen V) (D : closedBall (0:ℂ) 1 ≃ₜ closure V)
    (interior : ∀ z : closedBall (0:ℂ) 1, z.1 ∈ ball (0:ℂ) 1 ↔ (D z).1 ∈ V)
    (insideV : {x | riemannianEDistOf g p x < ENNReal.ofReal r} ⊆ V) :
    InjOn (framedExpMap g p) (ball (0:ℂ) r) := by
  obtain ⟨hV⟩ := disk_cut_free_local_open_disk_of_closed_disk D interior
  exact disk_cut_locus_free_local g p hrR compact nonpositive openV hV insideV

/-- **Cut-locus-free intrinsic ball on a global topological open disk `M ≃ₜ ball (0:ℂ) 1`.** -/
theorem disk_cut_locus_free_local_global_disk (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M)
    {r R : ℝ} (hrR : r ≤ R)
    (compact : IsCompact {x | riemannianEDistOf g p x ≤ ENNReal.ofReal R})
    (nonpositive : ∀ (x : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Z Z) v ≤ 0)
    (hM : M ≃ₜ ball (0:ℂ) 1) :
    InjOn (framedExpMap g p) (ball (0:ℂ) r) :=
  disk_cut_locus_free_local g p hrR compact nonpositive isOpen_univ
    ((Homeomorph.Set.univ M).trans hM) (subset_univ _)

/-- **Cut-locus-free intrinsic ball on a global topological plane `M ≃ₜ ℂ`.** -/
theorem disk_cut_locus_free_local_global_plane (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M)
    {r R : ℝ} (hrR : r ≤ R)
    (compact : IsCompact {x | riemannianEDistOf g p x ≤ ENNReal.ofReal R})
    (nonpositive : ∀ (x : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Z Z) v ≤ 0)
    (hM : M ≃ₜ ℂ) :
    InjOn (framedExpMap g p) (ball (0:ℂ) r) :=
  disk_cut_locus_free_local_global_disk g p hrR compact nonpositive (hM.trans Homeomorph.unitBall)

/-- **Compact simply connected case:** every closed intrinsic ball is compact, so Cartan–Hadamard
(`normal_intrinsic_ball_exp_bijective`) gives global injectivity of `framedExpMap g p`. -/
theorem disk_cut_locus_free_local_of_compact_simply_connected
    [CompactSpace M] [SimplyConnectedSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M) (r : ℝ)
    (nonpositive : ∀ (x : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Z Z) v ≤ 0) :
    InjOn (framedExpMap g p) (ball (0:ℂ) r) := by
  have proper : ∀ R : ℝ, IsCompact {x | riemannianEDistOf g p x ≤ ENNReal.ofReal R} := fun R =>
    (isClosed_le (disk_cut_free_dist_continuous g p) continuous_const).isCompact
  exact (normal_intrinsic_ball_exp_bijective g p proper nonpositive).1.injOn

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.disk_cut_free_local_jordan_domain
#print axioms TwoAxisHelicoid.disk_cut_locus_free_local
#print axioms TwoAxisHelicoid.disk_cut_locus_free_local_normal_ball
#print axioms TwoAxisHelicoid.disk_cut_locus_free_local_of_plane
#print axioms TwoAxisHelicoid.disk_cut_locus_free_local_of_closed_disk
#print axioms TwoAxisHelicoid.disk_cut_locus_free_local_global_disk
#print axioms TwoAxisHelicoid.disk_cut_locus_free_local_global_plane
#print axioms TwoAxisHelicoid.disk_cut_locus_free_local_of_compact_simply_connected
