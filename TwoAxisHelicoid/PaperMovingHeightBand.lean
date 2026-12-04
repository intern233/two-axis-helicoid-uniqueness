import TwoAxisHelicoid.PaperOrderedTransportBand
import TwoAxisHelicoid.CompactHeightSlabSheets
import Mathlib.Topology.Homotopy.Lifting

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology
open scoped Topology unitInterval

/-- Physical intersections with a closed surface between two continuously
varying heights. Projection remains proper even when neither edge is bounded
over the whole parameter space. -/
theorem moving_height_band_projection_proper {B X:Type*} [TopologicalSpace B] [TopologicalSpace X]
    {T:B×ℝ→X} (ct:Continuous T) {S:Set X} (closed:IsClosed S)
    {u v:B→ℝ} (cu:Continuous u) (cv:Continuous v) (lt:∀ x,u x<v x) :
    let D: Set (B×ℝ):={p|p.2∈Icc (u p.1) (v p.1) ∧ T p∈S}
    IsProperMap (fun p:D=>p.1.1) := by
  intro D
  let J (z:B×unitInterval) := (z.1,u z.1+(z.2:ℝ)*(v z.1-u z.1))
  have cj : Continuous J := by dsimp [J]; fun_prop
  let C:=J ⁻¹' (T ⁻¹' S)
  have cc : IsClosed C := (closed.preimage ct).preimage cj
  let t (p:D) := (p.1.2-u p.1.1)/(v p.1.1-u p.1.1)
  have hp (p:D) : 0<v p.1.1-u p.1.1 := sub_pos.mpr (lt _)
  have ti (p:D) : t p∈Icc (0:ℝ) 1 := by
    obtain ⟨lo,hi⟩:=p.2.1
    exact ⟨div_nonneg (sub_nonneg.mpr lo) (hp p).le,(div_le_one (hp p)).mpr (sub_le_sub_right hi _)⟩
  have inv (p:D) : J (p.1.1,⟨t p,ti p⟩)=p.1 := by
    refine Prod.ext ?_ ?_
    · rfl
    change u p.1.1 + ((p.1.2-u p.1.1)/(v p.1.1-u p.1.1))*(v p.1.1-u p.1.1)=p.1.2
    rw [div_mul_cancel₀ _ (hp p).ne'];ring
  have sj (z:C) : J z.1∈D := by
    refine ⟨⟨?_,?_⟩,z.2⟩
    have order:=sub_pos.mpr (lt z.1.1)
    obtain ⟨lo,hi⟩:=z.1.2.2
    change u z.1.1 ≤ u z.1.1+(z.1.2:ℝ)*(v z.1.1-u z.1.1)
    exact le_add_of_nonneg_right (mul_nonneg lo order.le)
    change u z.1.1+(z.1.2:ℝ)*(v z.1.1-u z.1.1) ≤ v z.1.1
    nlinarith only [mul_le_mul_of_nonneg_right z.1.2.2.2 (sub_nonneg.mpr (lt z.1.1).le)]
  have cparam : Continuous t := by
    dsimp [t]
    exact ((continuous_snd.comp continuous_subtype_val).sub (cu.comp (continuous_fst.comp continuous_subtype_val))).div
      ((cv.comp (continuous_fst.comp continuous_subtype_val)).sub (cu.comp (continuous_fst.comp continuous_subtype_val))) (fun p=>(hp p).ne')
  have inC (p:D) : (p.1.1,⟨t p,ti p⟩)∈C := by
    change T (J _)∈S; rw [inv]; exact p.2.2
  let H:D ≃ₜ C := {
    toFun:=fun p=>⟨(p.1.1,⟨t p,ti p⟩),inC p⟩
    invFun:=fun z=>⟨J z.1,sj z⟩
    left_inv:=fun p=>Subtype.ext (inv p)
    right_inv:=by
      intro z
      apply Subtype.ext
      refine Prod.ext ?_ ?_
      · rfl
      apply Subtype.ext
      change ((u z.1.1+(z.1.2:ℝ)*(v z.1.1-u z.1.1))-u z.1.1)/(v z.1.1-u z.1.1)=(z.1.2:ℝ)
      apply (div_eq_iff (sub_pos.mpr (lt z.1.1)).ne').mpr
      ring
    continuous_toFun:=((continuous_fst.comp continuous_subtype_val).prodMk (cparam.subtype_mk ti)).subtype_mk inC
    continuous_invFun:=(cj.comp continuous_subtype_val).subtype_mk sj }
  exact (isProperMap_fst_of_compactSpace (X:=B) (Y:=unitInterval)).comp
    (cc.isClosedEmbedding_subtypeVal.isProperMap.comp H.isProperMap)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.moving_height_band_projection_proper
