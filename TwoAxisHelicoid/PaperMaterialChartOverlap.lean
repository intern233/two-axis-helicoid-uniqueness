import TwoAxisHelicoid.PaperMaterialLoopSeam
import TwoAxisHelicoid.PaperRawTransportOrder
import Mathlib.Analysis.Convex.PathConnected

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric
open scoped unitInterval

/-- Agreement and strict separation of two transverse material heights
propagate from a single point across a path-connected chart overlap. -/
theorem material_chart_overlap_order {K : Set ℂ} (H : ℂ → Set ℝ) (δ : ℝ)
    (tracks : ∀ γ : C(unitInterval,ℂ), (∀ t, γ t∈K) → ∀ u v : unitInterval→ℝ,
      Continuous u → Continuous v → (∀ t, |u t|<δ ∧ |v t|<δ) →
      (∀ t,u t∈H (γ t)) → (∀ t,v t∈H (γ t)) →
      (u 0=v 0 → u=v) ∧ (u 0<v 0 → ∀ t,u t<v t))
    {W : Set ℂ} (connected : IsPathConnected W) (within : W⊆K) (u v : ℂ→ℝ)
    (cu : ContinuousOn u W) (cv : ContinuousOn v W)
    (small : ∀ z∈W, |u z|<δ ∧ |v z|<δ)
    (hit : ∀ z∈W, u z∈H z ∧ v z∈H z) {o : ℂ} (ho : o∈W) :
    (u o=v o → EqOn u v W) ∧ (u o<v o → ∀ z∈W,u z<v z) := by
  have compare (z : ℂ) (hz : z∈W) : (u o=v o → u z=v z) ∧ (u o<v o → u z<v z) := by
    let join:=connected.joinedIn o ho z hz
    let γ:=join.somePath
    have mem (t : unitInterval) : γ t∈W := join.somePath_mem t
    have cmp:=tracks γ.toContinuousMap (fun t=>within (mem t)) (u ∘ γ) (v ∘ γ)
      (cu.comp_continuous γ.continuous mem) (cv.comp_continuous γ.continuous mem)
      (fun t=>small _ (mem t)) (fun t=>(hit _ (mem t)).1) (fun t=>(hit _ (mem t)).2)
    constructor
    · intro e
      have first := cmp.1 (by simpa only [Function.comp_apply,Path.source] using e)
      simpa only [Function.comp_apply,Path.target] using congrFun first 1
    · intro lt
      simpa only [Function.comp_apply,Path.target] using cmp.2
        (by simpa only [Function.comp_apply,Path.source] using lt) 1
  exact ⟨fun e z hz=>(compare z hz).1 e,fun lt z hz=>(compare z hz).2 lt⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.material_chart_overlap_order
