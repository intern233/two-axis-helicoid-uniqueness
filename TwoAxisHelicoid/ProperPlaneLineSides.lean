import TwoAxisHelicoid.ProperLineSchoenflies
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Connected

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Complex Topology Function

/-- No actual embedding of a real line fills the plane. The proof uses
the connected punctured plane and the disconnected punctured real line. -/
theorem embedded_plane_line_has_outside (f : ℝ → ℂ) (embedded : IsEmbedding f) :
    ∃ a : ℂ, a∉range f := by
  by_contra absent
  have onto : Surjective f := by
    intro a
    by_contra missing
    exact absent ⟨a,missing⟩
  have image : f '' ({0}ᶜ : Set ℝ)={f 0}ᶜ := by
    ext z
    constructor
    · rintro ⟨t,ht,rfl⟩ equal
      exact ht (embedded.injective equal)
    · intro hz
      obtain ⟨t,rfl⟩ := onto z
      exact ⟨t,fun equal => hz (congrArg f equal),rfl⟩
  have connected : IsPreconnected ({0}ᶜ : Set ℝ) := embedded.isInducing.isPreconnected_image.mp (by
    rw [image]
    exact (isConnected_compl_singleton_of_one_lt_rank (by simp) (f 0)).isPreconnected)
  have zeroIn := connected.ordConnected.out
    (by norm_num : (-1 : ℝ)∈({0}ᶜ : Set ℝ))
    (by norm_num : (1 : ℝ)∈({0}ᶜ : Set ℝ))
    (by norm_num : (0 : ℝ)∈Icc (-1 : ℝ) 1)
  exact zeroIn rfl

/-- Global straightening requires only the actual proper embedded line. -/
theorem proper_plane_line_straightens (f : ℝ → ℂ) (closed : IsClosedEmbedding f) :
    ∃ H : ℂ ≃ₜ ℂ, ∀ t : ℝ, H (f t)=(t : ℂ) := by
  obtain ⟨a,outside⟩ := embedded_plane_line_has_outside f closed.isEmbedding
  exact proper_line_straightening f closed a outside

/-- The two sides are actual nonempty open contractible sets whose
common frontier is the actual proper line. -/
theorem proper_plane_line_two_sides (f : ℝ → ℂ) (closed : IsClosedEmbedding f) :
    ∃ A B : Set ℂ, IsOpen A ∧ IsOpen B ∧ IsConnected A ∧ IsConnected B ∧
      ContractibleSpace A ∧ ContractibleSpace B ∧ Disjoint A B ∧
      (range f)ᶜ=A∪B ∧ frontier A=range f ∧ frontier B=range f := by
  obtain ⟨H,straight⟩ := proper_plane_line_straightens f closed
  let U := {z : ℂ | 0<z.im}
  let V := {z : ℂ | z.im<0}
  let A := H ⁻¹' U
  let B := H ⁻¹' V
  have openU : IsOpen U := isOpen_lt continuous_const continuous_im
  have openV : IsOpen V := isOpen_lt continuous_im continuous_const
  let : ContractibleSpace U := (convex_halfSpace_im_gt 0).contractibleSpace
    ⟨I,by simp⟩
  let : ContractibleSpace V := (convex_halfSpace_im_lt 0).contractibleSpace
    ⟨-I,by simp⟩
  let : ContractibleSpace A := (H.sets (s := A) (t := U) rfl).contractibleSpace
  let : ContractibleSpace B := (H.sets (s := B) (t := V) rfl).contractibleSpace
  have realLine (z : ℂ) : z∈range f ↔ (H z).im=0 := by
    constructor
    · rintro ⟨t,rfl⟩
      rw [straight]
      rfl
    · intro real
      refine ⟨(H z).re,H.injective ?_⟩
      rw [straight]
      apply Complex.ext <;> simp [real]
  have frontierU : frontier U={z : ℂ | z.im=0} := by
    rw [frontier,openU.interior_eq]
    change closure {z : ℂ | 0<z.im}\{z : ℂ | 0<z.im}=_
    rw [closure_setOfPred_lt_im]
    ext z
    simp only [mem_sdiff,mem_ofPred_eq,not_lt]
    exact ⟨fun h => le_antisymm h.2 h.1,fun h => by simp [h]⟩
  have frontierV : frontier V={z : ℂ | z.im=0} := by
    rw [frontier,openV.interior_eq]
    change closure {z : ℂ | z.im<0}\{z : ℂ | z.im<0}=_
    rw [closure_setOfPred_im_lt]
    ext z
    simp only [mem_sdiff,mem_ofPred_eq,not_lt]
    exact ⟨fun h => le_antisymm h.1 h.2,fun h => by simp [h]⟩
  refine ⟨A,B,openU.preimage H.continuous,openV.preimage H.continuous,
    isConnected_iff_connectedSpace.mpr inferInstance,isConnected_iff_connectedSpace.mpr inferInstance,
    inferInstance,inferInstance,?_,?_,?_,?_⟩
  · exact disjoint_left.mpr (fun z ha hb =>
      (lt_trans (show 0<(H z).im from ha) (show (H z).im<0 from hb)).false)
  · ext z
    change z∉range f ↔ 0<(H z).im ∨ (H z).im<0
    rw [realLine]
    change (H z).im≠0 ↔ 0<(H z).im ∨ (H z).im<0
    exact ne_iff_lt_or_gt.trans or_comm
  · rw [← H.preimage_frontier,frontierU]
    ext z
    exact (realLine z).symm
  · rw [← H.preimage_frontier,frontierV]
    ext z
    exact (realLine z).symm

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.proper_plane_line_straightens
#print axioms TwoAxisHelicoid.proper_plane_line_two_sides
