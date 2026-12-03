import TwoAxisHelicoid.OnePointPlaneCharts
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Subpath
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.Contractible

/-! Elementary two-open gluing for simple connectivity, with the one-point compactification
of the complex plane as its geometric application. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology
open scoped unitInterval
open Path.Homotopic.Quotient
variable {X : Type} [TopologicalSpace X]

private theorem pathsWithinSimplyConnected {W : Set X} (hW : IsSimplyConnected W)
    {x y : X} (p q : Path x y) (hp : ∀ t, p t ∈ W) (hq : ∀ t, q t ∈ W) :
    p.Homotopic q := by
  let _ := hW.simplyConnectedSpace
  have hx : x ∈ W := by simpa using hp 0
  have hy : y ∈ W := by simpa using hp 1
  let lift (v : Path x y) (hv : ∀ t, v t ∈ W) : Path (⟨x,hx⟩ : W) ⟨y,hy⟩ :=
    { toFun := fun t => ⟨v t,hv t⟩
      continuous_toFun := v.continuous.subtype_mk _
      source' := Subtype.ext v.source
      target' := Subtype.ext v.target }
  let f : C(W,X) := ⟨Subtype.val,continuous_subtype_val⟩
  exact (SimplyConnectedSpace.paths_homotopic (lift p hp) (lift q hq)).map f

private def tracksBasePaths {b : X} (r : (x : X) → Path b x) {x y : X}
    (p : Path x y) : Prop := (mk (r x)).trans (mk p) = mk (r y)

private theorem tracksCast {b : X} (r : (x : X) → Path b x) {x y x' y' : X}
    (p : Path x y) (hx : x'=x) (hy : y'=y) :
    tracksBasePaths r (p.cast hx hy) ↔ tracksBasePaths r p := by
  cases hx; cases hy; rfl

/-- A path subdivided by an open cover is determined up to homotopy by its endpoint paths if
this holds on every cover member. -/
private theorem tracksOpenCover {ι : Type} (W : ι → Set X) (hW : ∀ i, IsOpen (W i))
    (cover : ∀ x, ∃ i, x ∈ W i) {b : X} (r : (x : X) → Path b x)
    (localTrack : ∀ {x y : X} (p : Path x y) (i : ι), (∀ t, p t ∈ W i) → tracksBasePaths r p)
    {x y : X} (p : Path x y) : tracksBasePaths r p := by
  obtain ⟨t,ht,hm,⟨n,hn⟩,pieces⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval (c := fun i => p ⁻¹' W i)
      (fun i => (hW i).preimage p.continuous) (fun v _ => mem_iUnion.mpr (cover (p v)))
  have initPart (k : ℕ) : tracksBasePaths r (p.subpath (t 0) (t k)) := by
    induction k with
    | zero => simp [tracksBasePaths]
    | succ k ih =>
      obtain ⟨i,hi⟩ := pieces k
      have hpiece := localTrack (p.subpath (t k) (t (k+1))) i (fun u => by
        have he : p.subpath (t k) (t (k+1)) u ∈ range (p.subpath (t k) (t (k+1))) := mem_range_self _
        rw [Path.range_subpath_of_le _ _ _ (hm (Nat.le_succ k))] at he
        obtain ⟨v,hv,h⟩ := he
        rw [← h]
        exact hi hv)
      unfold tracksBasePaths at *
      rw [← Path.Homotopic.mk_subpath_trans_mk_subpath p (t 0) (t k) (t (k+1)),
        ← trans_assoc,ih,hpiece]
  have doneTrack := initPart n
  rw [ht,hn n (le_refl n),Path.subpath_zero_one,tracksCast] at doneTrack
  exact doneTrack

/-- A union of two simply connected open sets with nonempty path-connected intersection
is simply connected. -/
theorem simplyConnectedSpace_twoOpen (U V : Set X) (ou : IsOpen U) (ov : IsOpen V)
    (whole : ∀ x, x ∈ U ∨ x ∈ V) (hu : IsSimplyConnected U) (hv : IsSimplyConnected V)
    (huv : IsPathConnected (U ∩ V)) : SimplyConnectedSpace X := by
  classical
  obtain ⟨b,hb⟩ := huv.nonempty
  obtain ⟨r,hr⟩ : ∃ r : (x : X) → Path b x, ∀ x,
      (x ∈ U → ∀ t, r x t ∈ U) ∧ (x ∈ V → ∀ t, r x t ∈ V) := by
    apply Classical.axiomOfChoice (r := fun (x : X) (p : Path b x) =>
      (x ∈ U → ∀ t, p t ∈ U) ∧ (x ∈ V → ∀ t, p t ∈ V))
    intro x
    by_cases xu : x ∈ U
    · by_cases xv : x ∈ V
      · obtain ⟨p,hp⟩ := huv.joinedIn b hb x ⟨xu,xv⟩
        exact ⟨p,fun _ t => (hp t).1,fun _ t => (hp t).2⟩
      · obtain ⟨p,hp⟩ := hu.isPathConnected.joinedIn b hb.1 x xu
        exact ⟨p,fun _ => hp,fun h => (xv h).elim⟩
    · obtain ⟨p,hp⟩ := hv.isPathConnected.joinedIn b hb.2 x ((whole x).resolve_left xu)
      exact ⟨p,fun h => (xu h).elim,fun _ => hp⟩
  let W : Bool → Set X := fun i => if i then U else V
  have openW (i : Bool) : IsOpen (W i) := by cases i <;> simp [W,ou,ov]
  have memW (x : X) : ∃ i, x ∈ W i := by
    rcases whole x with h|h
    · exact ⟨true,h⟩
    · exact ⟨false,h⟩
  have only {x y : X} (p : Path x y) (i : Bool) (inside : ∀ t, p t ∈ W i) : tracksBasePaths r p := by
    have hx : x∈W i := by simpa using inside 0
    have hy : y∈W i := by simpa using inside 1
    have inW {z : X} (hz : z∈W i) (t : I) : r z t ∈ W i := by
      cases i
      · exact (hr z).2 hz t
      · exact (hr z).1 hz t
    have hsc : IsSimplyConnected (W i) := by cases i <;> first | exact hv | exact hu
    apply Path.Homotopic.Quotient.eq.mpr
    apply pathsWithinSimplyConnected hsc ((r x).trans p) (r y) _ (inW hy)
    intro t
    have ht : (r x).trans p t ∈ range ((r x).trans p) := mem_range_self _
    rw [Path.trans_range] at ht
    rcases ht with ⟨v,hv'⟩ | ⟨v,hv'⟩
    · exact hv' ▸ inW hx v
    · exact hv' ▸ inside v
  refine simply_connected_iff_paths_homotopic'.mpr ⟨?_,?_⟩
  · exact ⟨⟨b⟩,fun x y => ⟨(r x).symm.trans (r y)⟩⟩
  · intro x y p q
    have hp := tracksOpenCover W openW memW r (@only) p
    have hq := tracksOpenCover W openW memW r (@only) q
    apply Path.Homotopic.Quotient.eq.mp
    have h := congrArg (fun a => (mk (r x)).symm.trans a) (hp.trans hq.symm)
    simpa only [← trans_assoc,symm_trans,refl_trans] using h

/-- The Riemann sphere viewed purely topologically is simply connected. -/
theorem onePointComplex_simplyConnected : SimplyConnectedSpace (OnePoint ℂ) := by
  let U : Set (OnePoint ℂ) := {p | p≠OnePoint.infty}
  let V : Set (OnePoint ℂ) := {p | p≠((0:ℂ):OnePoint ℂ)}
  have ou : IsOpen U := isClosed_singleton.isOpen_compl
  have ov : IsOpen V := isClosed_singleton.isOpen_compl
  have hu : IsSimplyConnected U :=
    (onePointFiniteHomeomorph ℂ).symm.toHomotopyEquiv.simplyConnectedSpace
  let inv := onePointPlaneChartChange (0:ℂ)
  have hpre : inv ⁻¹' U = V := by
    ext p
    change inv p ≠ OnePoint.infty ↔ p ≠ ((0:ℂ):OnePoint ℂ)
    rw [← onePointPlaneChartChange_at (0:ℂ)]
    exact inv.injective.ne_iff
  have hv : IsSimplyConnected V := hpre ▸ (inv.isSimplyConnected_preimage.mpr hu)
  have remains : IsPathConnected ({0}ᶜ : Set ℂ) := by
    apply isPathConnected_iff_pathConnectedSpace.mpr
    have e := unitsHomeomorphNeZero (G₀ := ℂ)
    exact e.surjective.pathConnectedSpace e.continuous
  have rangeEq : (fun z : ℂ => (z : OnePoint ℂ)) '' ({0}ᶜ : Set ℂ) = U ∩ V := by
    ext p
    induction p using OnePoint.rec with
    | infty => simp [U,V,OnePoint.coe_ne_infty]
    | coe z => simp [U,V,OnePoint.coe_ne_infty]
  have huv : IsPathConnected (U ∩ V) := rangeEq ▸ remains.image OnePoint.continuous_coe
  apply simplyConnectedSpace_twoOpen U V ou ov _ hu hv huv
  intro x
  by_cases h : x=OnePoint.infty
  · exact Or.inr (h ▸ OnePoint.infty_ne_coe _)
  · exact Or.inl h

theorem sphereMarked_simplyConnected {Y : Type} [TopologicalSpace Y]
    (h : Nonempty (Y ≃ₜ OnePoint ℂ)) : SimplyConnectedSpace Y := by
  let _ := onePointComplex_simplyConnected
  exact h.some.toHomotopyEquiv.simplyConnectedSpace

end TwoAxisHelicoid.Paper
