import TwoAxisHelicoid.PaperHomologicalSurfaceIntersection
import TwoAxisHelicoid.PaperGeometricSpinIntersectionLaw

/-! The unique geometric intersection pairing on singular mod-two H1 of a
connected spin Riemann surface. Its value occurs in the local spin surgery
formula for the same embedded representative of the sum class. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology Bundle
open scoped Topology ContDiff Manifold BigOperators
variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

def realizesSmoothSurfaceIntersection (P : SurfaceIntersectionBilin Y) : Prop :=
  ∀ (u : SpinEmbeddedCircle Y) (v : C(OrientationCircle,Y)),
    ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) 1 (circleRealParameter v) → Function.Injective v →
    spinCurvesMutuallyTransverse u.curve.map v →
    P u.homology (geometricCircleHomologyClass v)=((range u.curve.map ∩ range v).ncard:ZMod 2)

theorem spinSurfaceIntersection_evaluates (h : spinEmbeddedCirclesGenerate Y) :
    realizesSmoothSurfaceIntersection (spinSurfaceIntersection h) := by
  intro u v sv iv tr
  rw [spinSurfaceIntersection_generator_left]
  exact (smoothEmbeddedCurveDual_eval u.curve u.smooth u.injective v sv iv tr).symm

theorem spinSurfaceIntersection_unique (h : spinEmbeddedCirclesGenerate Y)
    (B : SurfaceIntersectionBilin Y) (hB : realizesSmoothSurfaceIntersection B) :
    B=spinSurfaceIntersection h := by
  classical
  have each (u v : SpinEmbeddedCircle Y) : B u.homology v.homology=v.dual u.homology := by
    let K := (smooth_embedded_circle_has_annular_collar v.curve v.smooth v.injective).choose
    obtain ⟨F,a,δ,hf,pos,dp,eq⟩ := (smooth_embedded_circle_has_annular_collar v.curve v.smooth v.injective).choose_spec
    obtain ⟨w,hom,sw,iw,tr,count⟩ := embedded_pair_has_common_regular_parallel u.curve u.curve.smooth u.injective v.curve K F hf pos dp eq
    have cmp := hB u w sw iw tr.swap
    rw [inter_comm,←geometricCircleHomologyClass_of_free_homotopy hom] at cmp
    exact cmp.trans count
  apply LinearMap.ext
  intro x
  apply h.ext_duals
  intro v
  obtain ⟨J,inst,c,rep⟩ := h x
  rw [←rep,map_sum,map_sum,LinearMap.sum_apply,LinearMap.sum_apply]
  exact Finset.sum_congr rfl (fun i _=>(each (c i) v).trans (spinSurfaceIntersection_generator_right h _ v).symm)

section
variable [ConnectedSpace Y]
    (E : Y → Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
    [∀ b,Module ℝ (E b)] [∀ b,IsScalarTower ℝ ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E]
    [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)] (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y:=Y))
    (hμ : IsSurfaceSpinSquare E μ)

include hμ in
theorem connected_spin_surface_unique_geometric_intersection :
    ∃! B : SurfaceIntersectionBilin Y, realizesSmoothSurfaceIntersection B := by
  let : LocallyPathConnectedSpace Y := ChartedSpace.locallyPathConnectedSpace ℂ Y
  let : PathConnectedSpace Y := PathConnectedSpace.of_locallyPathConnectedSpace
  let h := connected_spin_surface_generated_by_embedded_circles E μ hμ
  exact ⟨spinSurfaceIntersection h,spinSurfaceIntersection_evaluates h,spinSurfaceIntersection_unique h⟩

theorem connected_spin_surface_geometric_intersection_and_surgery :
    ∃ B : SurfaceIntersectionBilin Y, realizesSmoothSurfaceIntersection B ∧
      (∀ x y,B x y=B y x) ∧ (∀ x,B x x=0) ∧
      ∀ u v : SpinEmbeddedCircle Y, spinCurvesMutuallyTransverse u.curve.map v.curve.map →
      ∃ (J : Type) (_ : Fintype J) (w : J→RegularSpinCurve Y),
        (∀ j,ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter (w j).map)) ∧ IsEmbedding (spinFamilyMap w) ∧
        spinFamilyH1 w=u.homology+v.homology ∧
        spinFamilyValue E μ hμ w=u.curve.spinValue E μ hμ+v.curve.spinValue E μ hμ+B u.homology v.homology := by
  let : LocallyPathConnectedSpace Y := ChartedSpace.locallyPathConnectedSpace ℂ Y
  let : PathConnectedSpace Y := PathConnectedSpace.of_locallyPathConnectedSpace
  let h := connected_spin_surface_generated_by_embedded_circles E μ hμ
  refine ⟨spinSurfaceIntersection h,spinSurfaceIntersection_evaluates h,spinSurfaceIntersection_symmetric h,
    spinSurfaceIntersection_alternating h,?_⟩
  intro u v tr
  change ∃ (J : Type) (_ : Fintype J) (w : J→RegularSpinCurve Y), _ ∧ _ ∧ _ ∧
    spinFamilyValue E μ hμ w=_+_+spinSurfaceIntersection h u.homology (geometricCircleHomologyClass v.curve.map)
  rw [spinSurfaceIntersection_evaluates h u v.curve.map v.curve.smooth v.injective tr]
  exact embedded_pair_has_geometric_spin_intersection_sum E μ hμ u.curve v.curve u.smooth v.smooth u.injective v.injective tr

end
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.connected_spin_surface_unique_geometric_intersection
#print axioms TwoAxisHelicoid.Paper.connected_spin_surface_geometric_intersection_and_surgery
