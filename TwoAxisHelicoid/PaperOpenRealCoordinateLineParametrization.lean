import TwoAxisHelicoid.PaperBoundedOpenHeightInterval
import Mathlib.Order.Interval.Set.IsoIoo
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Order.MonotoneContinuity
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology

/-- A connected space with a genuine open real coordinate admits a
parametrization by the whole real line, even when the coordinate range
has finite or one-sided endpoints. -/
theorem open_real_coordinate_gives_real_line {M : Type*} [TopologicalSpace M] [ConnectedSpace M]
    {f : M → ℝ} (emb : IsOpenEmbedding f) : Nonempty (ℝ ≃ₜ M) := by
  let I := Ioo (-1 : ℝ) 1
  let e : ℝ ≃ₜ I := (orderIsoIooNegOneOne ℝ).toHomeomorph
  let b := (Subtype.val : I → ℝ) ∘ e ∘ f
  have be : IsOpenEmbedding b := isOpen_Ioo.isOpenEmbedding_subtypeVal.comp (e.isOpenEmbedding.comp emb)
  let T := range b
  have inside : T ⊆ I := by rintro _ ⟨y,rfl⟩; exact (e (f y)).property
  obtain ⟨lt,bound⟩ := bounded_connected_open_real_interval be.isOpen_range (isConnected_range be.continuous)
    ⟨-1,fun y hy => (inside hy).1.le⟩ ⟨1,fun y hy => (inside hy).2.le⟩
  let lo := sInf T
  let hi := sSup T
  let c := (hi-lo)/2
  let d := (lo+hi)/2
  have pos : 0 < c := half_pos (sub_pos.mpr lt)
  let a := affineHomeomorph c d pos.ne'
  have eq : a '' I = Ioo lo hi := by
    rw [show a '' I = Ioo (c*(-1)+d) (c*1+d) from affineHomeomorph_image_Ioo c d (-1) 1 pos]
    congr 1 <;> dsimp [c,d] <;> ring
  let scale : I ≃ₜ Ioo lo hi := (a.image I).trans (Homeomorph.setCongr eq)
  exact ⟨e.trans (scale.trans ((Homeomorph.setCongr bound).symm.trans be.isEmbedding.toHomeomorph.symm))⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.open_real_coordinate_gives_real_line
