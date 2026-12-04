import TwoAxisHelicoid.PaperSingularPlaqueLimitGerm
import TwoAxisHelicoid.PaperMovingPlaqueCoordinates
import TwoAxisHelicoid.PaperFilledLeafPlaqueGerm
import TwoAxisHelicoid.GraphLevelSignFactor

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex Matrix
open scoped Topology ContDiff

def physicalPlaquePoint (T:(Fin 3→ℝ)≃L[ℝ](Fin 3→ℝ)) (v:ℂ→ℝ) (o:E3) (p:ℝ × ℂ):E3:=
  coordinateToEuclidean (T (graphCartesianPoint v p))+o

theorem physicalPlaquePoint_inverse (T:(Fin 3→ℝ)≃L[ℝ](Fin 3→ℝ)) (v:ℂ→ℝ) (o y:E3):
    physicalPlaquePoint T v o (physicalPlaqueGap T v o y,physicalPlaqueParameter T o y)=y := by
  unfold physicalPlaquePoint physicalPlaqueGap physicalPlaqueParameter
  rw [graphCartesianPoint_reconstruct,T.apply_symm_apply]
  exact sub_add_cancel _ _

theorem physicalPlaquePoint_coordinates (T:(Fin 3→ℝ)≃L[ℝ](Fin 3→ℝ)) (v:ℂ→ℝ) (o:E3) (p:ℝ × ℂ):
    (physicalPlaqueGap T v o (physicalPlaquePoint T v o p),physicalPlaqueParameter T o (physicalPlaquePoint T v o p))=p := by
  let Y:=physicalPlaquePoint T v o p
  have coord:T.symm (surfaceCartesianEquiv (Y-o))=graphCartesianPoint v p:=by
    change T.symm (surfaceCartesianEquiv ((coordinateToEuclidean (T (graphCartesianPoint v p))+o)-o))=_
    rw [add_sub_cancel_right,surfaceCartesian_toEuclidean,T.symm_apply_apply]
  have param:physicalPlaqueParameter T o Y=p.2:=by
    change spatialGraphProjection 0 1 (T.symm (surfaceCartesianEquiv (Y-o)))=_
    rw [coord]
    rfl
  apply Prod.ext
  · change T.symm (surfaceCartesianEquiv (Y-o)) 2-v (physicalPlaqueParameter T o Y)=p.1
    rw [coord,param]
    change v p.2+p.1-v p.2=p.1
    ring
  · exact param

theorem physicalPlaquePoint_graph (T:(Fin 3→ℝ)≃L[ℝ](Fin 3→ℝ)) (v:ℂ→ℝ) (o:E3) (z:ℂ):
    physicalPlaquePoint T v o (0,z)=coordinateToEuclidean (physicalPlaqueGraph T v o z) := by
  simp [physicalPlaquePoint,physicalPlaqueGraph,graphCartesianPoint,euclideanGraph]

theorem physicalPlaqueParameter_tends_to_center (T:(Fin 3→ℝ)≃L[ℝ](Fin 3→ℝ)) (o:E3):
    Tendsto (physicalPlaqueParameter T o) (𝓝 o) (𝓝 0):=by
  have h:Continuous (physicalPlaqueParameter T o):=(spatialGraphProjection 0 1).continuous.comp
    (T.symm.continuous.comp (surfaceCartesianEquiv.continuous.comp (continuous_id.sub continuous_const)))
  have he:physicalPlaqueParameter T o o=0:=by simp [physicalPlaqueParameter]
  exact he ▸ h.continuousAt.tendsto

theorem coincident_plaque_zero_sets_in_ambient_neighborhood
    (T B:(Fin 3→ℝ)≃L[ℝ](Fin 3→ℝ)) (v w:ℂ→ℝ) (o:E3)
    (germ:Filter.map (physicalPlaqueGraph T v o) (𝓝 0)=Filter.map (physicalPlaqueGraph B w o) (𝓝 0)) :
    ∀ᶠ y in 𝓝 o,physicalPlaqueGap T v o y=0 ↔ physicalPlaqueGap B w o y=0 := by
  have imp (T B:(Fin 3→ℝ)≃L[ℝ](Fin 3→ℝ)) (v w:ℂ→ℝ)
      (g:Filter.map (physicalPlaqueGraph T v o) (𝓝 0)=Filter.map (physicalPlaqueGraph B w o) (𝓝 0)):
      ∀ᶠ y in 𝓝 o,physicalPlaqueGap T v o y=0 → physicalPlaqueGap B w o y=0:=by
    let Z:Set (Fin 3→ℝ):={q|physicalPlaqueGap B w o (coordinateToEuclidean q)=0}
    have zeros:Z∈Filter.map (physicalPlaqueGraph B w o) (𝓝 0):=by
      change ∀ᶠ z in 𝓝 (0:ℂ),physicalPlaqueGap B w o (coordinateToEuclidean (physicalPlaqueGraph B w o z))=0
      exact Eventually.of_forall (fun z=>by rw [←physicalPlaquePoint_graph]; exact congrArg Prod.fst (physicalPlaquePoint_coordinates B w o (0,z)))
    rw [←g] at zeros
    have h:∀ᶠ z in 𝓝 (0:ℂ),physicalPlaqueGraph T v o z∈Z:=zeros
    filter_upwards [(physicalPlaqueParameter_tends_to_center T o).eventually h] with y hy
    intro eq
    have recon:=physicalPlaquePoint_inverse T v o y
    rw [eq,physicalPlaquePoint_graph] at recon
    exact recon ▸ hy
  filter_upwards [imp T B v w germ,imp B T w v germ.symm] with y h k
  exact ⟨h,k⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.coincident_plaque_zero_sets_in_ambient_neighborhood
