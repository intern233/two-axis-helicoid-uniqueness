import TwoAxisHelicoid.PaperSkewSpinKernelParity
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Dual.Defs

/-! Local constancy of intersection parity for the split complex symmetric jet space.
The fixed maximal isotropic may have a nontrivial intersection with either coordinate
axis. The moving maximal isotropic is given in an ordinary graph chart. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Module
open LinearMap (BilinForm)

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- In the split symmetric space V ⊕ V*, the intersection dimension of a fixed
self-orthogonal subspace F with a varying isotropic graph has constant parity
on the whole graph chart. -/
theorem split_spin_jet_intersection_finrank_mod_two
    (F : Submodule ℂ (V × Module.Dual ℂ V))
    (selfOrth : ∀ z, z ∈ F ↔ ∀ w ∈ F, z.2 w.1 + w.2 z.1 = 0)
    (T : BilinForm ℂ V) (skew : ∀ x y, T x y = -T y x) :
    finrank ℂ (F ⊓ T.graph : Submodule ℂ (V × Module.Dual ℂ V)) % 2 =
      finrank ℂ (F.map (LinearMap.fst ℂ V (Module.Dual ℂ V))) % 2 := by
  classical
  let p : F →ₗ[ℂ] V := (LinearMap.fst ℂ V (Module.Dual ℂ V)).comp F.subtype
  let K := LinearMap.range p
  obtain ⟨j, hj⟩ := p.rangeRestrict.exists_rightInverse_of_surjective p.range_rangeRestrict
  have point (x : K) : ((j x : F) : V × Module.Dual ℂ V).1 = x.val := by
    exact congrArg Subtype.val (LinearMap.congr_fun hj x)
  let s : K →ₗ[ℂ] Module.Dual ℂ V :=
    (LinearMap.snd ℂ V (Module.Dual ℂ V)).comp (F.subtype.comp j)
  let B : BilinForm ℂ K := (LinearMap.comp T K.subtype - s).compl₂ K.subtype
  have loc (x : K) (w : F) : s x w.val.1 + w.val.2 x.val = 0 := by
    have h := ((selfOrth _).mp (j x).property) w.val w.property
    rw [point x] at h
    exact h
  have Bskew (x y : K) : B x y = -B y x := by
    change T x.val y.val - s x y.val = -(T y.val x.val - s y x.val)
    have h := loc x (j y)
    rw [point y] at h
    change s x y.val + s y x.val = 0 at h
    linear_combination skew x.val y.val - h
  have criterion (x : K) :
      x ∈ LinearMap.ker B ↔ (x.val, T x.val) ∈ F := by
    constructor
    · intro hx
      apply (selfOrth _).mpr
      intro w hw
      let y : K := ⟨w.1, ⟨⟨w,hw⟩,rfl⟩⟩
      have hz := LinearMap.congr_fun (show B x = 0 from hx) y
      change T x.val w.1 - s x w.1 = 0 at hz
      rw [show (T x.val) w.1 = s x w.1 from sub_eq_zero.mp hz]
      exact loc x ⟨w,hw⟩
    · intro hx
      apply LinearMap.ext
      intro y
      have h₁ := (selfOrth _).mp hx (j y).val (j y).property
      have h₂ := loc x (j y)
      rw [point y] at h₁ h₂
      change T x.val y.val - s x y.val = 0
      linear_combination h₁ - h₂
  let toMeet : LinearMap.ker B →ₗ[ℂ] (F ⊓ T.graph : Submodule ℂ (V × Module.Dual ℂ V)) :=
    { toFun := fun x => ⟨(x.val.val, T x.val.val), (criterion x.val).mp x.property, rfl⟩
      map_add' := fun _ _ => Subtype.ext <| Prod.ext rfl (map_add ..)
      map_smul' := fun _ _ => Subtype.ext <| Prod.ext rfl (T.map_smul ..) }
  have inj : Function.Injective toMeet := by
    intro x y e
    exact Subtype.ext <| Subtype.ext <| congrArg (fun a => a.val.1) e
  have surj : Function.Surjective toMeet := by
    rintro ⟨⟨x,cov⟩, hx, hxcov⟩
    have eq : cov = T x := hxcov
    subst cov
    let z : K := ⟨x,⟨⟨(x,T x), hx⟩,rfl⟩⟩
    exact ⟨⟨z,(criterion z).mpr hx⟩,rfl⟩
  rw [← (LinearEquiv.ofBijective toMeet ⟨inj,surj⟩).finrank_eq,
    skew_form_kernel_finrank_mod_two B Bskew]
  have equalRange : K = F.map (LinearMap.fst ℂ V (Module.Dual ℂ V)) := by
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨w.val, w.property, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨⟨w,hw⟩,rfl⟩
  rw [equalRange]


/-- An isotropic subspace transverse to the vertical axis lies in the skew graph
chart. This version uses only subspace geometry; a skew matrix need not be supplied. -/
theorem split_spin_jet_transverse_parity (F L : Submodule ℂ (V × Module.Dual ℂ V))
    (selfOrth : ∀ z, z ∈ F ↔ ∀ w ∈ F, z.2 w.1 + w.2 z.1 = 0)
    (isotropic : ∀ z ∈ L, ∀ w ∈ L, z.2 w.1 + w.2 z.1 = 0)
    (transverse : Function.Bijective (Prod.fst ∘ L.subtype)) :
    finrank ℂ (F ⊓ L : Submodule ℂ (V × Module.Dual ℂ V)) % 2 =
      finrank ℂ (F.map (LinearMap.fst ℂ V (Module.Dual ℂ V))) % 2 := by
  obtain ⟨T,rfl⟩ := Submodule.exists_eq_graph transverse
  apply split_spin_jet_intersection_finrank_mod_two F selfOrth T
  intro x y
  exact eq_neg_of_add_eq_zero_left (isotropic (x,T x) rfl (y,T y) rfl)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.split_spin_jet_intersection_finrank_mod_two
#print axioms TwoAxisHelicoid.Paper.split_spin_jet_transverse_parity
