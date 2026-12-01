import TwoAxisHelicoid.CompactPatchProjection
import TwoAxisHelicoid.RegularProjectionLocalChart

namespace TwoAxisHelicoid
open Complex Set Filter Topology
open scoped Topology ContDiff RealInnerProductSpace

/-- A point of Euclidean space is determined by its orthogonal
projection and its signed height. -/
theorem normal_projection_height_injective {V : SurfaceEuclideanSpace} (unit : ‖V‖=1)
    {a b : SurfaceEuclideanSpace}
    (projection : (normalReferencePlane V).orthogonalProjectionOnto a=
      (normalReferencePlane V).orthogonalProjectionOnto b)
    (height : ⟪a,V⟫=⟪b,V⟫) : a=b := by
  have equal := congrArg (fun q : normalReferencePlane V => (q:SurfaceEuclideanSpace)) projection
  simp only [normalReferencePlane_projection unit,fixedNormalProjection_apply,
    projectedTangentVelocity] at equal
  rw [height] at equal
  exact (sub_left_inj).mp equal

/-- Failure of injectivity of the projected differential produces an
actual nonzero tangent vector parallel to the projection direction. -/
theorem noninjective_projection_vertical_tangent {V : SurfaceEuclideanSpace}
    (unit : ‖V‖=1) {D : ℂ →L[ℝ] SurfaceEuclideanSpace}
    (regular : Function.Injective D)
    (critical : ¬Function.Injective ((normalReferencePlane V).orthogonalProjectionOnto.comp D)) :
    ∃ v : ℂ, v≠0 ∧ ∃ t : ℝ, t≠0 ∧ D v=t • V := by
  let A := (normalReferencePlane V).orthogonalProjectionOnto.comp D
  change ¬Function.Injective A at critical
  unfold Function.Injective at critical
  push Not at critical
  obtain ⟨v,w,equal,different⟩ := critical
  have nonzero : v-w≠0 := sub_ne_zero.mpr different
  have kernel : A (v-w)=0 := by rw [map_sub,equal,sub_self]
  have projected : fixedNormalProjection V (D (v-w))=0 := by
    have h := congrArg (fun q : normalReferencePlane V => (q:SurfaceEuclideanSpace)) kernel
    simpa only [A,ContinuousLinearMap.comp_apply,normalReferencePlane_projection unit,
      ZeroMemClass.coe_zero] using h
  have direction : D (v-w)=⟪D (v-w),V⟫ • V := by
    simp only [fixedNormalProjection_apply,projectedTangentVelocity] at projected
    exact sub_eq_zero.mp projected
  refine ⟨v-w,nonzero,⟪D (v-w),V⟫,?_,direction⟩
  intro zero
  rw [zero,zero_smul] at direction
  exact nonzero (regular (direction.trans D.map_zero.symm))

/-- Two different points of the same projected patch component above
one base point force a true vertical tangent somewhere above the base
region. The proof uses compactness, embeddedness and the differential of
the actual surface; a graphical decomposition is not assumed. -/
theorem compact_embedded_nongraph_has_critical_projection {M : Type*}
    [TopologicalSpace M] [LocallyConnectedSpace M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (continuousY : Continuous Y) (embedded : Function.Injective Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    {K : Set M} (compactK : IsCompact K) {V c : SurfaceEuclideanSpace} (unit : ‖V‖=1)
    {D : Set (normalReferencePlane V)} (openD : IsOpen D)
    (edge : ∀ q∈frontier K, (normalReferencePlane V).orthogonalProjectionOnto
      (coordinateToEuclidean (Y q)-c)∉D)
    (p a b : CompactProjectionDomain K (fun q =>
      (normalReferencePlane V).orthogonalProjectionOnto (coordinateToEuclidean (Y q)-c)) D)
    (sameComponentA : a∈connectedComponent p) (sameComponentB : b∈connectedComponent p)
    (different : a≠b)
    (sameProjection : (normalReferencePlane V).orthogonalProjectionOnto
      (coordinateToEuclidean (Y a.1.1)-c)=
      (normalReferencePlane V).orthogonalProjectionOnto (coordinateToEuclidean (Y b.1.1)-c)) :
    ∃ q∈K, (normalReferencePlane V).orthogonalProjectionOnto
      (coordinateToEuclidean (Y q)-c)∈D ∧
      ¬Function.Injective ((normalReferencePlane V).orthogonalProjectionOnto.comp
        (coordinateToEuclidean.comp (fderiv ℝ
          (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)))) := by
  let X := coordinateToEuclidean ∘ Y
  let f := fun q => (normalReferencePlane V).orthogonalProjectionOnto (X q-c)
  let h := fun q => ⟪X q-c,V⟫
  have continuousX : Continuous X := coordinateToEuclidean.continuous.comp continuousY
  have continuousF : Continuous f :=
    (normalReferencePlane V).orthogonalProjectionOnto.continuous.comp
      (continuousX.sub continuous_const)
  have continuousH : Continuous h := (continuousX.sub continuous_const).inner continuous_const
  by_contra missing
  push Not at missing
  have localHomeo := regular_projection_isLocalHomeomorphOn regular unit
    (U:=K∩f ⁻¹' D) (fun q hq => missing q hq.1 hq.2) (c:=c)
  have separates : ∀ a∈K, ∀ b∈K, f a=f b → h a=h b → a=b := by
    intro a _ b _ projected height
    apply embedded
    apply surfaceCartesianEquiv.symm.injective
    exact (sub_left_inj).mp (normal_projection_height_injective unit projected height)
  have injective := compact_patch_projection_component_injective compactK
    continuousF continuousH openD edge localHomeo separates p
  exact different (injective sameComponentA sameComponentB sameProjection)

end TwoAxisHelicoid
