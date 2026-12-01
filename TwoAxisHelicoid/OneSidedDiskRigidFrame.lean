import TwoAxisHelicoid.OrientedSpatialPoleFrame
import TwoAxisHelicoid.SpatialGramFrames

namespace TwoAxisHelicoid
open Complex Matrix Set Metric Topology
open scoped Matrix RealInnerProductSpace

theorem disk_cartesian_inner (a b : Fin 3 → ℝ) :
    ⟪coordinateToEuclidean a,coordinateToEuclidean b⟫ = a ⬝ᵥ b := by
  rw [coordinateToEuclidean_apply,coordinateToEuclidean_apply,EuclideanSpace.inner_toLp_toLp,
    star_trivial,dotProduct_comm]

/-- Choose a proper Euclidean rotation whose third component measures
the given unit normal. This applies also to the two vertical normals. -/
theorem disk_frame_with_prescribed_halfspace (n : SurfaceEuclideanSpace) (unit : ‖n‖=1) :
    ∃ T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ),
      (∀ x y, T x ⬝ᵥ T y=x ⬝ᵥ y) ∧ (∀ x y, T x ⨯₃ T y=T (x ⨯₃ y)) ∧
      ∀ x, T x 2=⟪coordinateToEuclidean x,n⟫ := by
  let m := surfaceCartesianEquiv n
  have back : coordinateToEuclidean m=n := surfaceEuclidean_toCartesian n
  have mm : m ⬝ᵥ m=1 := by rw [←disk_cartesian_inner,back,real_inner_self_eq_norm_sq,unit,one_pow]
  have perpendicular : ∃ u : Fin 3 → ℝ, u≠0 ∧ u ⬝ᵥ m=0 := by
    by_cases vertical : m 0=0 ∧ m 1=0
    · exact ⟨![1,0,0],fun z => one_ne_zero (congrFun z 0),by
        simp [dotProduct,Fin.sum_univ_succ,vertical.1]⟩
    · let u : Fin 3 → ℝ := ![-m 1,m 0,0]
      refine ⟨u,?_,?_⟩
      · intro z
        have a : m 0=0 := congrFun z 1
        have b : -m 1=0 := congrFun z 0
        exact vertical ⟨a,neg_eq_zero.mp b⟩
      · simp [u,dotProduct,Fin.sum_univ_succ]; ring
  obtain ⟨u,nz,um⟩ := perpendicular
  let A := spatialUnitVector u
  have aa : A ⬝ᵥ A=1 := spatialUnitVector_unit nz
  have am : A ⬝ᵥ m=0 := by dsimp only [A,spatialUnitVector]; rw [smul_dotProduct,um,smul_zero]
  have ma : m ⬝ᵥ A=0 := (dotProduct_comm m A).trans am
  let B := m ⨯₃ A
  have bb : B ⬝ᵥ B=1 := by dsimp only [B]; rw [cross_dot_cross,mm,aa,ma,am]; norm_num
  have ab : A ⬝ᵥ B=0 := dot_cross_self _ _
  have normal : A ⨯₃ B=m := by dsimp only [B]; rw [cross_cross_eq_smul_sub_smul',aa,ma,one_smul,zero_smul,sub_zero]
  obtain ⟨T,ortho,oriented,third⟩ := oriented_frame_with_last_normal A B aa bb ab
  refine ⟨T,ortho,oriented,?_⟩
  intro x
  rw [third x,normal,←back,disk_cartesian_inner,dotProduct_comm]

/-- For an affine orthogonal change of frame the speed of the unit
normal in every chart direction is unchanged, including its translation
part. -/
theorem disk_rigid_frame_normal_speed (T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ))
    (ortho : ∀ u v, T u ⬝ᵥ T v=u ⬝ᵥ v) (oriented : ∀ u v, T u ⨯₃ T v=T (u ⨯₃ v))
    (b : Fin 3 → ℝ) (Y : ℂ → Fin 3 → ℝ) (p w : ℂ) :
    ‖fderiv ℝ (euclideanUnitChartNormal (fun z => b+T (Y z))) p w‖ =
      ‖fderiv ℝ (euclideanUnitChartNormal Y) p w‖ := by
  have eq : euclideanUnitChartNormal (fun z => b+T (Y z))=euclideanUnitChartNormal (T ∘ Y) := by
    funext z
    rw [euclidean_chart_normal_eq_unitCross,euclidean_chart_normal_eq_unitCross]
    change coordinateToEuclidean (unitCrossNormal
      (fderiv ℝ (fun z => b+(T ∘ Y) z) z 1) (fderiv ℝ (fun z => b+(T ∘ Y) z) z I))=_
    rw [fderiv_const_add]
  rw [eq]
  exact (oriented_spatial_frame_derivative_lengths ortho oriented Y p w).1

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.disk_frame_with_prescribed_halfspace
#print axioms TwoAxisHelicoid.disk_rigid_frame_normal_speed
