import TwoAxisHelicoid.PaperSmoothTorusCurve
import TwoAxisHelicoid.PaperSpinLocalQuadratic
import TwoAxisHelicoid.PaperTorusDisjointHomology

/-! Neighborhood invariance for the original actual embedded regular C¹
curve. Its covering lift, period and positive spin field are all derived. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Topology Bundle
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1800000
variable (L : PeriodPair) (E F : PeriodTorus L → Type*)
  [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
  [∀ b,TopologicalSpace (F b)] [∀ b,AddCommGroup (F b)] [∀ b,Module ℂ (F b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ F)] [FiberBundle ℂ F] [VectorBundle ℂ ℂ F]
  (μ : Bundle.TotalSpace ℂ E → TorusCotangentTotal L) (hμ : Continuous μ)
  (ν : Bundle.TotalSpace ℂ F → TorusCotangentTotal L) (hν : Continuous ν)
  (hμbase : ∀ v : Bundle.TotalSpace ℂ E,(μ v).1=v.1)
  (hνbase : ∀ v : Bundle.TotalSpace ℂ F,(ν v).1=v.1)
  (hμhom : ∀ (b : PeriodTorus L) (a : ℂ) (v : E b),
    (show ℂ →L[ℂ] ℂ from (μ ⟨b,a • v⟩).2)=a^2 • (show ℂ →L[ℂ] ℂ from (μ ⟨b,v⟩).2))
  (hνhom : ∀ (b : PeriodTorus L) (a : ℂ) (v : F b),
    (show ℂ →L[ℂ] ℂ from (ν ⟨b,a • v⟩).2)=a^2 • (show ℂ →L[ℂ] ℂ from (ν ⟨b,v⟩).2))
  (hμsurj : Function.Surjective μ) (hνsurj : Function.Surjective ν)

theorem actualSpinQuadratic_original_curve_locality
    (U : Set (PeriodTorus L))
    (K : {v : Bundle.TotalSpace ℂ E // v.1∈U} ≃ₜ {v : Bundle.TotalSpace ℂ F // v.1∈U})
    (hKbase : ∀ v,(K v).1.1=v.1.1) (hKμ : ∀ v,ν (K v).1=μ v.1)
    (u : C(OrientationCircle,PeriodTorus L)) (embedded : IsEmbedding u)
    (smooth : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) 1 (fun t : ℝ=>u (t:OrientationCircle)))
    (regular : ∀ t : ℝ,deriv (fun r : ℝ=>chartAt ℂ (u (t:OrientationCircle))
      (u (r:OrientationCircle))) t≠0) (inU : range u⊆U) :
    actualSpinQuadratic L E μ hμ hμbase hμhom hμsurj (torusCircleHomologyClass L u)=
      actualSpinQuadratic L F ν hν hνbase hνhom hνsurj (torusCircleHomologyClass L u) := by
  obtain ⟨γ,η,hγ,proj,period,derivative⟩:=smooth_torus_orientation_circle_period L u smooth
  have hregular:∀ t,deriv γ t≠0:=fun t=>by rw [derivative];exact regular t
  have hc:torusCircleHomologyClass L u=torusLoopHomologyClass L
      (periodicPlaneCurveLoop L γ hγ.continuous η period):=
    torusLoopHomologyClass_congr L _ _ (fun s=>(proj s.1).symm)
  rw [hc]
  apply actualSpinQuadratic_local_isomorphism_without_lift_input L E F μ hμ ν hν
    hμbase hνbase hμhom hνhom hμsurj hνsurj U K hKbase hKμ
    γ hγ η period hregular u embedded proj
  intro t
  rw [proj]
  exact inU ⟨(t.1:OrientationCircle),rfl⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.actualSpinQuadratic_original_curve_locality
