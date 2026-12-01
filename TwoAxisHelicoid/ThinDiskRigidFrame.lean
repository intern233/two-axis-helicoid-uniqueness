import TwoAxisHelicoid.OneSidedDiskRigidFrame
import TwoAxisHelicoid.PhysicalMinimalSimilarity

namespace TwoAxisHelicoid
open Complex Set Metric Matrix Topology
open scoped Matrix RealInnerProductSpace ContDiff Manifold

/-- A genuine proper rigid motion sends the prescribed center to zero
and the prescribed unit normal to the third coordinate. The original
surface carrier and charts are retained. Minimality, regularity, actual
radial derivatives and unit-normal speeds are transported explicitly. -/
theorem regular_minimal_surface_vertical_frame
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℝ,ℂ) ∞ M] (Y : M → Fin 3 → ℝ)
    (embedding : IsClosedEmbedding Y)
    (regular : ∀ p, RegularImmersionChart Y (chartAt ℂ p))
    (minimal : ∀ p,
      coordinateMeanCurvature (Y ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p)=0)
    (c n : SurfaceEuclideanSpace) (unit : ‖n‖=1) :
    let X := coordinateToEuclidean ∘ Y
    ∃ T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ),
      (∀ u v, T u ⬝ᵥ T v=u ⬝ᵥ v) ∧
      (∀ u v, T u ⨯₃ T v=T (u ⨯₃ v)) ∧
      let W := fun q : M => -T (surfaceCartesianEquiv c)+T (Y q)
      let Z := coordinateToEuclidean ∘ W
      IsClosedEmbedding W ∧ (∀ p, RegularImmersionChart W (chartAt ℂ p)) ∧
      (∀ p, coordinateMeanCurvature (W ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p)=0) ∧
      (∀ q, dist (Z q) 0=dist (X q) c) ∧
      (∀ q, W q 2=⟪X q-c,n⟫) ∧
      (∀ (a : M) (z v : ℂ) (q : M),
        ⟪coordinateToEuclidean (fderiv ℝ (W ∘ (chartAt ℂ a).symm) z v),-Z q⟫=
        ⟪coordinateToEuclidean (fderiv ℝ (Y ∘ (chartAt ℂ a).symm) z v),c-X q⟫) ∧
      ∀ (a : M) (z v : ℂ),
        ‖fderiv ℝ (euclideanUnitChartNormal (W ∘ (chartAt ℂ a).symm)) z v‖=
        ‖fderiv ℝ (euclideanUnitChartNormal (Y ∘ (chartAt ℂ a).symm)) z v‖ := by
  intro X
  obtain ⟨T,ortho,cross,third⟩ := disk_frame_with_prescribed_halfspace n unit
  let C := surfaceCartesianEquiv c
  have center : coordinateToEuclidean C=c := surfaceEuclidean_toCartesian c
  let b := -T C
  let W := fun q : M => b+T (Y q)
  let Z := coordinateToEuclidean ∘ W
  have val (q : M) : W q=T (Y q-C) := by
    dsimp [W,b]
    rw [map_sub]
    abel
  have move (q : M) : coordinateToEuclidean (Y q-C)=X q-c := by
    rw [map_sub,center]
    rfl
  have radius (q : M) : dist (Z q) 0=dist (X q) c := by
    change dist (coordinateToEuclidean (W q)) 0=_
    rw [dist_zero_right,val,euclidean_speed_of_orthogonal_frame ortho,move,dist_eq_norm]
  have derivative (a : M) (z v : ℂ) :
      fderiv ℝ (W ∘ (chartAt ℂ a).symm) z v=
        T (fderiv ℝ (Y ∘ (chartAt ℂ a).symm) z v) := by
    change fderiv ℝ (fun w => b+(T ∘ (Y ∘ (chartAt ℂ a).symm)) w) z v=_
    rw [fderiv_const_add,T.comp_fderiv]
    rfl
  have movedReg (a : M) : RegularImmersionChart W (chartAt ℂ a) := by
    intro z hz
    obtain ⟨smooth,inj⟩ := regular a z hz
    refine ⟨contDiffAt_const.add (T.contDiff.contDiffAt.comp z smooth),?_⟩
    intro u v eq
    apply inj
    apply T.injective
    simpa only [derivative] using eq
  have movedMin (a : M) := coordinate_minimal_orthogonal_affine T ortho b (minimal a)
  have movedEmb : IsClosedEmbedding W :=
    (Homeomorph.addLeft b).isClosedEmbedding.comp
      (T.toHomeomorph.isClosedEmbedding.comp embedding)
  refine ⟨T,ortho,cross,movedEmb,movedReg,movedMin,radius,?_,?_,?_⟩
  · intro q
    change W q 2=_
    rw [val,third,move]
  · intro a z v q
    have inward : -Z q=coordinateToEuclidean (T (C-Y q)) := by
      change -coordinateToEuclidean (W q)=_
      rw [val,← map_neg,← T.map_neg,neg_sub]
    have original : c-X q=coordinateToEuclidean (C-Y q) := by
      rw [map_sub,center]
      rfl
    rw [derivative,inward,disk_cartesian_inner,ortho,original,disk_cartesian_inner]
  · intro a z v
    exact disk_rigid_frame_normal_speed T ortho cross b
      (Y ∘ (chartAt ℂ a).symm) z v

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.regular_minimal_surface_vertical_frame
