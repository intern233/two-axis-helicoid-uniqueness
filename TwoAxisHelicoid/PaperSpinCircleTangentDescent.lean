import TwoAxisHelicoid.PaperSpinCurveParameterSmoothness
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Topology Bundle CategoryTheory SmoothPlanarSpin
open scoped Topology ContDiff Manifold

def spinPeriodicCircleMap {X:Type*} [TopologicalSpace X] (f:C(ℝ,X)) (per:Periodic f 1) : C(OrientationCircle,X) :=
  ⟨per.lift,(QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr f.continuous⟩

theorem spin_circle_homeomorphism_preserves_h1 (k:OrientationCircle ≃ₜ OrientationCircle)
    (c:geometricSingularH1 OrientationCircle) : geometricSingularH1Map (⟨k,k.continuous⟩:C(OrientationCircle,OrientationCircle)) c=c := by
  let F:=geometricSingularH1Map (⟨k,k.continuous⟩:C(OrientationCircle,OrientationCircle))
  let G:=geometricSingularH1Map (⟨k.symm,k.symm.continuous⟩:C(OrientationCircle,OrientationCircle))
  have idH:(⟨k.symm,k.symm.continuous⟩:C(OrientationCircle,OrientationCircle)).comp (⟨k,k.continuous⟩:C(OrientationCircle,OrientationCircle))=ContinuousMap.id _ := by ext; simp
  have left (b:geometricSingularH1 OrientationCircle):G (F b)=b := by
    change (geometricSingularH1Map (⟨k,k.continuous⟩:C(OrientationCircle,OrientationCircle)) ≫ geometricSingularH1Map (⟨k.symm,k.symm.continuous⟩:C(OrientationCircle,OrientationCircle))) b=b
    rw [←singular_mod_two_map_comp,idH,singular_mod_two_map_id];rfl
  obtain ⟨x,hx⟩:=fundamentalCircleGenerator_spans (F fundamentalCircleGenerator)
  have eq:F fundamentalCircleGenerator=fundamentalCircleGenerator := by
    rcases zmod_two_cases x with h|h
    · rw [h,zero_smul] at hx
      have fixed:=left fundamentalCircleGenerator
      rw [hx,map_zero] at fixed
      exact hx.trans fixed
    · rwa [h,one_smul] at hx
  obtain ⟨z,rfl⟩:=fundamentalCircleGenerator_spans c
  rw [map_smul,show geometricSingularH1Map (⟨k,k.continuous⟩:C(OrientationCircle,OrientationCircle)) fundamentalCircleGenerator=fundamentalCircleGenerator from eq]

variable {Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

def spinEmbeddedCircleTangentMap (u:SpinEmbeddedCircle Y):C(OrientationCircle,SurfaceNonzeroTangent Y) := by
  let r:=fun t=>(⟨u.smooth t,u.curve.regular t⟩:SmoothRegularSurfaceGerm (circleRealParameter u.curve.map) t)
  let f:=smoothCurveRealTangent (circleRealParameter u.curve.map) r
  have per:Periodic f 1 := by
    intro t
    apply Subtype.ext
    refine Bundle.TotalSpace.ext (circleRealParameter_periodic u.curve.map t) ?_
    apply heq_of_eq
    exact surfaceCurveVelocity_periodic u.curve.map t
  exact spinPeriodicCircleMap f per

theorem spin_embedded_circle_tangent_class (u:SpinEmbeddedCircle Y) :
    geometricCircleHomologyClass (spinEmbeddedCircleTangentMap u)=u.curve.tangentClass := by
  apply congrArg geometricLoopHomologyClass
  rfl

theorem spin_circle_homology_reparam {X:Type} [TopologicalSpace X] (f:C(OrientationCircle,X)) (k:OrientationCircle ≃ₜ OrientationCircle) :
    geometricCircleHomologyClass (f.comp (⟨k,k.continuous⟩:C(OrientationCircle,OrientationCircle)))=geometricCircleHomologyClass f := by
  let K:C(OrientationCircle,OrientationCircle):=⟨k,k.continuous⟩
  let i:=ContinuousMap.id OrientationCircle
  have ev:=spin_circle_homeomorphism_preserves_h1 k (geometricCircleHomologyClass i)
  change geometricSingularH1Map K (geometricCircleHomologyClass i)=geometricCircleHomologyClass i at ev
  rw [geometricCircleHomologyClass_map] at ev
  change geometricCircleHomologyClass K=geometricCircleHomologyClass i at ev
  exact (geometricCircleHomologyClass_map f K).symm.trans ((congrArg (geometricSingularH1Map f) ev).trans (geometricCircleHomologyClass_map f i))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_circle_homology_reparam
#print axioms TwoAxisHelicoid.Paper.spin_embedded_circle_tangent_class
