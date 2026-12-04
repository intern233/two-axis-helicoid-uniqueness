import TwoAxisHelicoid.PaperSpinMovingJetFrames
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Analysis.Normed.Module.RCLike.Basic

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Module Function Filter Set Metric
open scoped Topology

variable {P : Type*} [TopologicalSpace P]

/-- Closed incidence for a family of subspaces makes avoidance of any fixed
complement open. Compactness is applied to unit vectors in the ambient jets. -/
theorem spinPlane_disjoint_eventually {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℂ Z] [FiniteDimensional ℂ Z] (K : Submodule ℂ Z)
    (S : P → Submodule ℂ Z) (closed : IsClosed {x : P×Z | x.2∈S x.1})
    {p : P} (hp : ∀ z∈K,z∈S p → z=0) : ∀ᶠ t in 𝓝 p,∀ z∈K,z∈S t → z=0 := by
  let key := Metric.sphere (0:Z) 1
  have : CompactSpace key := isCompact_iff_compactSpace.mp (isCompact_sphere (0:Z) 1)
  let T := {x : P×key | x.2.val∈K ∧ x.2.val∈S x.1}
  have ht : IsClosed T := by
    exact (K.closed_of_finiteDimensional.preimage (continuous_subtype_val.comp continuous_snd)).inter
      (closed.preimage (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
  have proj := isClosedMap_fst_of_compactSpace T ht
  have out : p∈(Prod.fst '' T)ᶜ := by
    rintro ⟨⟨u,z⟩,hz,rfl⟩
    have eq := hp z.val hz.1 hz.2
    have no := z.property
    change dist z.val 0=1 at no
    simp [eq] at no
  filter_upwards [proj.isOpen_compl.mem_nhds out] with t good
  intro z hk hs
  by_contra nz
  let a : ℂ := (‖z‖:ℂ)⁻¹
  have norm : a • z∈key := by
    change dist (a • z) 0=1
    rw [dist_zero_right]
    exact norm_smul_inv_norm nz
  exact good ⟨(t,⟨a • z,norm⟩),⟨K.smul_mem a hk,(S t).smul_mem a hs⟩,rfl⟩

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
local notation "X" => V × Module.Dual ℂ V

/-- In ordinary finite-dimensional coefficient coordinates, closed membership
of the jet planes suffices for local parity. No family of bases is an input. -/
theorem spinJetPlane_closed_incidence_local_parity {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℂ Z] [FiniteDimensional ℂ Z] (coords : X ≃ₗ[ℂ] Z)
    (S : P → Submodule ℂ X) (dim : ∀ t,finrank ℂ (S t)=finrank ℂ V)
    (iso : ∀ t,∀ z∈S t,∀ w∈S t,z.2 w.1+w.2 z.1=0)
    (incidence : IsClosed {x : P×Z | coords.symm x.2∈S x.1})
    (L : Submodule ℂ X) (orth : ∀ z,z∈L ↔ ∀ w∈L,z.2 w.1+w.2 z.1=0) :
    IsLocallyConstant (fun t=>finrank ℂ (L ⊓ S t : Submodule ℂ X)%2) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro p
  let F := S p
  obtain ⟨W,anchor,isom⟩ := spinJetWittChart F (dim p) (splitLaurentJet_selfOrth_of_half_finrank F (iso p) (dim p))
  let π := (LinearMap.fst ℂ F (Module.Dual ℂ F)).comp W.symm.toLinearMap
  let K := LinearMap.ker (π.comp coords.symm.toLinearMap)
  let S' := fun t=>(S t).comap coords.symm.toLinearMap
  have avoid : ∀ z∈K,z∈S' p → z=0 := by
    intro z hk hz
    let a : F := ⟨coords.symm z,hz⟩
    have actual := W.symm_apply_eq.mpr (anchor a).symm
    change (W.symm (coords.symm z)).1=0 at hk
    change W.symm (coords.symm z)=(a,0) at actual
    rw [actual] at hk
    apply coords.symm.injective
    rw [map_zero]
    exact congrArg Subtype.val hk
  let A := L.comap W.toLinearMap
  have hA : ∀ z,z∈A ↔ ∀ w∈A,z.2 w.1+w.2 z.1=0 := by
    intro z
    change W z∈L ↔ _
    rw [orth]
    constructor
    · intro h w hw
      exact (isom z w).symm.trans (h (W w) hw)
    · intro h w hw
      obtain ⟨w,rfl⟩ := W.surjective w
      exact (isom z w).trans (h w hw)
  have localEq : ∀ᶠ t in 𝓝 p,finrank ℂ (L ⊓ S t : Submodule ℂ X)%2 =
      finrank ℂ (A.map (LinearMap.fst ℂ F (Module.Dual ℂ F)))%2 := by
    filter_upwards [spinPlane_disjoint_eventually K S' incidence avoid] with t ht
    let B := (S t).comap W.toLinearMap
    have isoB : ∀ z∈B,∀ w∈B,z.2 w.1+w.2 z.1=0 := by
      intro z hz w hw
      exact (isom z w).symm.trans (iso t (W z) hz (W w) hw)
    let project := (LinearMap.fst ℂ F (Module.Dual ℂ F)).comp B.subtype
    have no (a : B) (ha : project a=0) : a=0 := by
      have one : coords (W a.val)∈K := by
        change (W.symm (coords.symm (coords (W a.val)))).1=0
        simpa only [LinearEquiv.symm_apply_apply] using (show a.val.1=0 from ha)
      have two : coords (W a.val)∈S' t := by
        change coords.symm (coords (W a.val))∈S t
        simpa only [LinearEquiv.symm_apply_apply] using (show W a.val∈S t from a.property)
      have z := ht _ one two
      apply Subtype.ext
      change a.val=0
      exact W.injective (coords.injective (by simpa only [map_zero] using z))
    have pinj : Injective project := by
      intro x y e
      exact sub_eq_zero.mp (no (x-y) (by change x.val.1-y.val.1=0; exact sub_eq_zero.mpr e))
    have dimB : finrank ℂ B=finrank ℂ F := by
      change finrank ℂ ((S t).comap W.toLinearMap)=_
      rw [Submodule.comap_equiv_eq_map_symm,←(Submodule.equivMapOfInjective W.symm.toLinearMap W.symm.injective (S t)).finrank_eq]
      exact (dim t).trans (dim p).symm
    have trans : Bijective project :=
      ⟨pinj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (K:=ℂ) (V:=↥B) (V₂:=↥F) (f:=project) dimB).mp pinj⟩
    have d := split_spin_jet_transverse_parity A B hA isoB trans
    let T := L ⊓ S t
    have eq : T.map W.symm.toLinearMap=A⊓B := by rw [Submodule.map_equiv_eq_comap_symm]; rfl
    have rank := (Submodule.equivMapOfInjective W.symm.toLinearMap W.symm.injective T).finrank_eq
    rw [eq] at rank
    exact (congrArg (·%2) rank).trans d
  exact localEq.mono fun _ eq => eq.trans localEq.self_of_nhds.symm

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinPlane_disjoint_eventually
#print axioms TwoAxisHelicoid.Paper.spinJetPlane_closed_incidence_local_parity

