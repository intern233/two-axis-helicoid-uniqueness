import TwoAxisHelicoid.PaperLocalToGlobalNullSpin
import TwoAxisHelicoid.PaperSmoothPlanarProductH1
import TwoAxisHelicoid.PaperSmoothPlanarFiberParity
import Mathlib.Analysis.Normed.Module.Connected

noncomputable section
namespace TwoAxisHelicoid.Paper.SmoothPlanarSpin
open Set Topology Bundle Manifold CategoryTheory
open scoped Topology ContDiff Manifold Bundle

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y] [PathConnectedSpace Y]
    (E : Y → Type*) [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)]
    [∀ b, Module ℂ (E b)] [∀ b, Module ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y:=Y)) (sq : IsSurfaceSpinSquare E μ)

def spinFrameCoordinate (e : SurfaceNonzeroTangent Y ≃ₜ Y × PuncturedComplexSpinFiber) :
    C(SurfaceNonzeroTangent Y,PuncturedComplexSpinFiber) := ⟨fun w => (e w).2,continuous_snd.comp e.continuous⟩

/-- Over a globally framed real oriented surface the genuine spin double
cover splits into a base character and the mod-two winding of the frame
coordinate. Only compatibility with the foot map is required of the frame. -/
theorem framed_tangent_spin_character (e : SurfaceNonzeroTangent Y ≃ₜ Y × PuncturedComplexSpinFiber)
    (foot : ∀ w,(e w).1 = w.1.1) :
    ∃ l : geometricSingularH1 Y ⟶ spinCoefficient, ∀ c,
      surfaceTangentSpinCharacter E μ sq c = l (geometricSingularH1Map nonzeroTangentProjection c) +
        puncturedSpinParity (geometricSingularH1Map (spinFrameCoordinate e) c) := by
  classical
  let _ : PathConnectedSpace PuncturedComplexSpinFiber :=
    isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_compl_singleton_of_one_lt_rank (by simp) (0:ℂ))
  obtain ⟨b⟩ := (inferInstance : Nonempty Y)
  let z : PuncturedComplexSpinFiber := ⟨1,one_ne_zero⟩
  let f : C(SurfaceNonzeroTangent Y,Y × PuncturedComplexSpinFiber) := ⟨e,e.continuous⟩
  let g : C(Y × PuncturedComplexSpinFiber,SurfaceNonzeroTangent Y) := ⟨e.symm,e.symm.continuous⟩
  let χ := surfaceTangentSpinCharacter E μ sq
  let k := geometricSingularH1Map g ≫ χ
  let l := geometricSingularH1Map (spinProductLeft z) ≫ k
  let m := geometricSingularH1Map (spinProductRight b) ≫ k
  have inv : g.comp f = ContinuousMap.id _ := by ext1 w;exact e.symm_apply_apply w
  have base : (ContinuousMap.fst : C(Y × PuncturedComplexSpinFiber,Y)).comp f = nonzeroTangentProjection := by
    ext1 w
    exact foot w
  have basis (c : geometricSingularH1 (SurfaceNonzeroTangent Y)) :
      χ c = l (geometricSingularH1Map nonzeroTangentProjection c) + m (geometricSingularH1Map (spinFrameCoordinate e) c) := by
    have trace := congrArg (fun a => k a) (geometric_H1_product_slices b z (geometricSingularH1Map f c))
    dsimp only at trace
    rw [map_add] at trace
    have comp (a : geometricSingularH1 (SurfaceNonzeroTangent Y)) :
        geometricSingularH1Map g (geometricSingularH1Map f a) = a := by
      change (geometricSingularH1Map f ≫ geometricSingularH1Map g) a = a
      rw [← singular_mod_two_map_comp,inv,singular_mod_two_map_id]
      rfl
    have proj (a : geometricSingularH1 (SurfaceNonzeroTangent Y)) :
        geometricSingularH1Map (ContinuousMap.fst : C(Y × PuncturedComplexSpinFiber,Y)) (geometricSingularH1Map f a) =
        geometricSingularH1Map nonzeroTangentProjection a := by
      change (geometricSingularH1Map f ≫ geometricSingularH1Map ContinuousMap.fst) a = _
      rw [← singular_mod_two_map_comp,base]
    have direction (a : geometricSingularH1 (SurfaceNonzeroTangent Y)) :
        geometricSingularH1Map (ContinuousMap.snd : C(Y × PuncturedComplexSpinFiber,PuncturedComplexSpinFiber)) (geometricSingularH1Map f a) =
        geometricSingularH1Map (spinFrameCoordinate e) a := by
      change (geometricSingularH1Map f ≫ geometricSingularH1Map ContinuousMap.snd) a = _
      rw [← singular_mod_two_map_comp]
      rfl
    change χ (geometricSingularH1Map g (geometricSingularH1Map f c)) =
      l (geometricSingularH1Map ContinuousMap.fst (geometricSingularH1Map f c)) +
      m (geometricSingularH1Map ContinuousMap.snd (geometricSingularH1Map f c)) at trace
    rwa [comp,proj,direction] at trace
  have hit : ∃ c, m c = 1 := by
    let w : SurfaceNonzeroTangent Y := ⟨⟨b,(1:ℂ)⟩,(one_ne_zero : (1:ℂ)≠0)⟩
    let c := surfaceTangentFiberClass w
    refine ⟨geometricSingularH1Map (spinFrameCoordinate e) c,?_⟩
    have hc : geometricSingularH1Map nonzeroTangentProjection c = 0 := surfaceTangentFiberClass_projects_zero w
    have h := basis c
    rw [hc,map_zero,zero_add] at h
    exact h.symm.trans (surfaceTangentSpinCharacter_fiber E μ sq w)
  exact ⟨l,by simpa only [← puncturedSpinParity_unique m hit] using basis⟩

end TwoAxisHelicoid.Paper.SmoothPlanarSpin
#print axioms TwoAxisHelicoid.Paper.SmoothPlanarSpin.framed_tangent_spin_character
