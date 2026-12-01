import TwoAxisHelicoid.PaperComplexLineRootExtension
import Mathlib.Geometry.Manifold.VectorBundle.Basic

/-! Actual local holomorphic line isomorphisms from invertible scalar
coefficients in genuine given bundle trivializations. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 2600000
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
variable (E F : Y → Type*)
  [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)]
  [∀ b,TopologicalSpace (F b)] [∀ b,AddCommGroup (F b)] [∀ b,Module ℂ (F b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ F)] [FiberBundle ℂ F] [VectorBundle ℂ ℂ F] [ContMDiffVectorBundle ω ℂ F 𝓘(ℂ)]


variable (q : Y) (U : Set Y) (A : Y → ℂ)
  (hEU : U⊆(trivializationAt ℂ E q).baseSet)
  (hFU : U⊆(trivializationAt ℂ F q).baseSet)
  (hAn : ∀ y∈U,A y≠0)

def localFrameLineEquiv (y : Y) : E y ≃ₗ[ℂ] F y := by
  classical
  exact if hy : y∈U then
    ((trivializationAt ℂ E q).continuousLinearEquivAt ℂ y (hEU hy)).toLinearEquiv |>.trans
      ((LinearEquiv.smulOfNeZero ℂ ℂ (A y) (hAn y hy)).trans
        ((trivializationAt ℂ F q).continuousLinearEquivAt ℂ y (hFU hy)).toLinearEquiv.symm)
  else
    ((trivializationAt ℂ E y).continuousLinearEquivAt ℂ y (mem_baseSet_trivializationAt ℂ E y)).toLinearEquiv.trans
      ((trivializationAt ℂ F y).continuousLinearEquivAt ℂ y (mem_baseSet_trivializationAt ℂ F y)).toLinearEquiv.symm

omit [ChartedSpace ℂ Y] [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)]
  [ContMDiffVectorBundle ω ℂ F 𝓘(ℂ)] in
theorem localFrameLineEquiv_apply (y : Y) (hy : y∈U) (v : E y) :
    localFrameLineEquiv E F q U A hEU hFU hAn y v=
      (trivializationAt ℂ F q).symm y (A y*((trivializationAt ℂ E q) ⟨y,v⟩).2) := by
  unfold localFrameLineEquiv
  rw [dite_eq_left hy]
  rfl

omit [ChartedSpace ℂ Y] [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)]
  [ContMDiffVectorBundle ω ℂ F 𝓘(ℂ)] in
theorem localFrameLineEquiv_symm_apply (y : Y) (hy : y∈U) (v : F y) :
    (localFrameLineEquiv E F q U A hEU hFU hAn y).symm v=
      (trivializationAt ℂ E q).symm y ((A y)⁻¹*((trivializationAt ℂ F q) ⟨y,v⟩).2) := by
  unfold localFrameLineEquiv
  rw [dite_eq_left hy]
  rfl

theorem localFrameLineEquiv_holomorphic (hU : IsOpen U)
    (hA : ∀ y∈U,ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω A y) :
    ContMDiffOn (𝓘(ℂ).prod 𝓘(ℂ)) (𝓘(ℂ).prod 𝓘(ℂ)) ω
      (fun v : Bundle.TotalSpace ℂ E => (⟨v.1,localFrameLineEquiv E F q U A hEU hFU hAn v.1 v.2⟩ : Bundle.TotalSpace ℂ F))
      (Bundle.TotalSpace.proj ⁻¹' U) := by
  intro v0 hv0
  let e:=trivializationAt ℂ E q
  let f:=trivializationAt ℂ F q
  have hp:=Bundle.contMDiff_proj (F:=ℂ) (E:=E) (IB:=𝓘(ℂ)) (n:=ω) v0
  have ha:=(hA v0.1 hv0).comp v0 hp
  have he:=(e.contMDiffOn (IB:=𝓘(ℂ)) (n:=ω)).contMDiffAt
    (e.open_source.mem_nhds (e.mem_source.mpr (hEU hv0)))
  have hc := hp.prodMk (ha.mul he.snd)
  have ht : (v0.1,A v0.1*(e v0).2)∈f.target:=f.mem_target.mpr (hFU hv0)
  have hh:=((f.contMDiffOn_symm (IB:=𝓘(ℂ)) (n:=ω)).contMDiffAt
    (f.open_target.mem_nhds ht)).comp v0 hc
  apply ContMDiffAt.contMDiffWithinAt
  apply hh.congr_of_eventuallyEq
  filter_upwards [hp.continuousAt.eventually (hU.mem_nhds hv0)] with v hv
  change (⟨v.1,localFrameLineEquiv E F q U A hEU hFU hAn v.1 v.2⟩ : Bundle.TotalSpace ℂ F)=f.toOpenPartialHomeomorph.symm (v.1,A v.1*(e v).2)
  rw [localFrameLineEquiv_apply E F q U A hEU hFU hAn v.1 hv]
  exact f.mk_symm (hFU hv) _

theorem localFrameLineEquiv_inverse_holomorphic (hU : IsOpen U)
    (hA : ∀ y∈U,ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω A y) :
    ContMDiffOn (𝓘(ℂ).prod 𝓘(ℂ)) (𝓘(ℂ).prod 𝓘(ℂ)) ω
      (fun v : Bundle.TotalSpace ℂ F => (⟨v.1,(localFrameLineEquiv E F q U A hEU hFU hAn v.1).symm v.2⟩ : Bundle.TotalSpace ℂ E))
      (Bundle.TotalSpace.proj ⁻¹' U) := by
  intro v0 hv0
  let e:=trivializationAt ℂ E q
  let f:=trivializationAt ℂ F q
  have hp:=Bundle.contMDiff_proj (F:=ℂ) (E:=F) (IB:=𝓘(ℂ)) (n:=ω) v0
  have inv : ContDiffAt ℂ ω (fun z : ℂ => z⁻¹) (A v0.1):=contDiffAt_id.inv (hAn v0.1 hv0)
  have ha:=inv.contMDiffAt.comp v0 ((hA v0.1 hv0).comp v0 hp)
  have hf:=(f.contMDiffOn (IB:=𝓘(ℂ)) (n:=ω)).contMDiffAt
    (f.open_source.mem_nhds (f.mem_source.mpr (hFU hv0)))
  have hc := hp.prodMk (ha.mul hf.snd)
  have ht : (v0.1,(A v0.1)⁻¹*(f v0).2)∈e.target:=e.mem_target.mpr (hEU hv0)
  have hh:=((e.contMDiffOn_symm (IB:=𝓘(ℂ)) (n:=ω)).contMDiffAt
    (e.open_target.mem_nhds ht)).comp v0 hc
  apply ContMDiffAt.contMDiffWithinAt
  apply hh.congr_of_eventuallyEq
  filter_upwards [hp.continuousAt.eventually (hU.mem_nhds hv0)] with v hv
  change (⟨v.1,(localFrameLineEquiv E F q U A hEU hFU hAn v.1).symm v.2⟩ : Bundle.TotalSpace ℂ E)=e.toOpenPartialHomeomorph.symm (v.1,(A v.1)⁻¹*(f v).2)
  rw [localFrameLineEquiv_symm_apply E F q U A hEU hFU hAn v.1 hv]
  exact e.mk_symm (hEU hv) _

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.localFrameLineEquiv_holomorphic
#print axioms TwoAxisHelicoid.Paper.localFrameLineEquiv_inverse_holomorphic
