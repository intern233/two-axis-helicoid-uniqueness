import TwoAxisHelicoid.PaperSmoothPlanarRealTangent
import Mathlib.Geometry.Manifold.LocalDiffeomorph
/-! A smooth real planar chart gives an explicit frame of the true nonzero
complex tangent bundle, even when the chart is not conformal. -/
noncomputable section
namespace TwoAxisHelicoid.Paper.SmoothPlanarSpin
open Set Filter Topology Bundle Manifold TopologicalSpace
open scoped Topology ContDiff Manifold Bundle
local notation "Rplane" => 𝓘(ℝ,ℂ)
variable {Y Z : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [TopologicalSpace Z] [ChartedSpace ℂ Z]

def realTangentTransport [IsManifold Rplane ∞ Y] [IsManifold Rplane ∞ Z] (F : Y ≃ₘ^∞⟮Rplane,Rplane⟯ Z) :
    TangentBundle Rplane Y ≃ₜ TangentBundle Rplane Z where
  toFun := tangentMap Rplane Rplane F
  invFun := tangentMap Rplane Rplane F.symm
  left_inv w := by
    rw [← tangentMap_comp_at w (F.symm.contMDiff.mdifferentiable (by simp) _) (F.contMDiff.mdifferentiable (by simp) _)]
    have e : (F.symm : Z→Y) ∘ F=id := funext F.symm_apply_apply
    rw [e,tangentMap_id]; rfl
  right_inv w := by
    rw [← tangentMap_comp_at w (F.contMDiff.mdifferentiable (by simp) _) (F.symm.contMDiff.mdifferentiable (by simp) _)]
    have e : (F : Y→Z) ∘ F.symm=id := funext F.apply_symm_apply
    rw [e,tangentMap_id]; rfl
  continuous_toFun := (F.contMDiff.contMDiff_tangentMap (by simp : (0:WithTop ℕ∞)+1≤∞)).continuous
  continuous_invFun := (F.symm.contMDiff.contMDiff_tangentMap (by simp : (0:WithTop ℕ∞)+1≤∞)).continuous

theorem openPlaneTangentFrame_coordinate (D : Opens ℂ) (x y : D) (v : ℂ) :
    (trivializationAt ℂ (TangentSpace Rplane : D→Type) x (⟨y,v⟩ : TangentBundle Rplane D)).2=v := by
  change (tangentBundleCore Rplane D).coordChange (achart ℂ y) (achart ℂ x) y v=v
  simp only [tangentBundleCore,achart_def,OpenPartialHomeomorph.extend_coe,OpenPartialHomeomorph.extend_coe_symm,
    modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,Function.comp_id,Function.id_comp,range_id,fderivWithin_univ]
  have h : ((chartAt ℂ x) ∘ (chartAt ℂ y).symm) =ᶠ[𝓝 (chartAt ℂ y y)] id := by
    filter_upwards [(chartAt ℂ y).open_target.mem_nhds ((chartAt ℂ y).map_source (mem_chart_source ℂ y))] with w hw
    exact (chartAt ℂ y).right_inv hw
  rw [h.fderiv_eq,fderiv_id];rfl

def openPlaneRealFrame (D : Opens ℂ) : TangentBundle Rplane D ≃ₜ D × ℂ where
  toFun w := (w.1,w.2)
  invFun w := ⟨w.1,w.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro w
    have c := (FiberBundle.continuousAt_totalSpace ℂ (id : TangentBundle Rplane D → _)).mp (continuousAt_id (x:=w))
    exact c.1.prodMk (c.2.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun v=>(openPlaneTangentFrame_coordinate D w.1 v.1 v.2).symm)))
  continuous_invFun := by
    rw [continuous_iff_continuousAt]
    intro w
    apply (FiberBundle.continuousAt_totalSpace ℂ (fun a : D × ℂ => (⟨a.1,a.2⟩ : TangentBundle Rplane D))).mpr
    exact ⟨continuous_fst.continuousAt,continuous_snd.continuousAt.congr_of_eventuallyEq
      (Filter.Eventually.of_forall (fun v=>openPlaneTangentFrame_coordinate D w.1 v.1 v.2))⟩

variable [IsManifold 𝓘(ℂ) ω Y]
abbrev NonzeroPlane := ({0}ᶜ : Set ℂ)

def smoothPlaneTangentFrame (D : Opens ℂ) (F : Y ≃ₘ^∞⟮Rplane,Rplane⟯ D) :
    SurfaceNonzeroTangent Y ≃ₜ Y × NonzeroPlane := by
  let h := ((surfaceRealTangentHomeomorph (Y:=Y)).trans (realTangentTransport F)).trans (openPlaneRealFrame D)
  let d (y : Y) := F.mfderivToContinuousLinearEquiv (by simp) y
  let h' := h.trans (F.toHomeomorph.symm.prodCongr (Homeomorph.refl ℂ))
  let f (w : SurfaceNonzeroTangent Y) : Y × NonzeroPlane :=
    (w.1.1,⟨d w.1.1 w.1.2,fun e=>w.2 ((d w.1.1).injective (e.trans (d w.1.1).map_zero.symm))⟩)
  let g (w : Y × NonzeroPlane) : SurfaceNonzeroTangent Y :=
    ⟨h'.symm (w.1,w.2.1),by
      intro zero
      have eq := congrArg Prod.snd (h'.apply_symm_apply (w.1,w.2.1))
      change d _ (h'.symm (w.1,w.2.1)).2=w.2.1 at eq
      have atZero := congrArg (fun z : ℂ => (d (h'.symm (w.1,w.2.1)).1) z) zero
      exact w.2.2 (eq.symm.trans (atZero.trans ((d (h'.symm (w.1,w.2.1)).1).map_zero)))⟩
  have valf (w : SurfaceNonzeroTangent Y) : ((f w).1,(f w).2.1)=h' w.1 := Prod.ext (F.symm_apply_apply _).symm rfl
  refine ⟨⟨f,g,?_,?_⟩,?_,?_⟩
  · intro w
    apply Subtype.ext
    exact (congrArg h'.symm (valf w)).trans (h'.symm_apply_apply w.1)
  · intro w
    have eq := (valf (g w)).trans (h'.apply_symm_apply _)
    exact Prod.ext (congrArg (Prod.fst : Y × ℂ → Y) eq) (Subtype.ext (congrArg (Prod.snd : Y × ℂ → ℂ) eq))
  · have cf : Continuous (h' ∘ (Subtype.val : SurfaceNonzeroTangent Y → TangentBundle 𝓘(ℂ) Y)) := h'.continuous.comp continuous_subtype_val
    have eq : (fun w : SurfaceNonzeroTangent Y=>((f w).1,(f w).2.1))=h' ∘ Subtype.val := funext valf
    rw [←eq] at cf
    exact cf.fst.prodMk (cf.snd.subtype_mk _)
  · exact (h'.symm.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _

theorem smoothPlaneTangentFrame_apply (D : Opens ℂ) (F : Y ≃ₘ^∞⟮Rplane,Rplane⟯ D) (w : SurfaceNonzeroTangent Y) :
    (smoothPlaneTangentFrame D F w).1=w.1.1 ∧ ((smoothPlaneTangentFrame D F w).2:ℂ)=mfderiv Rplane Rplane F w.1.1 w.1.2 := ⟨rfl,rfl⟩

end TwoAxisHelicoid.Paper.SmoothPlanarSpin
#print axioms TwoAxisHelicoid.Paper.SmoothPlanarSpin.smoothPlaneTangentFrame
