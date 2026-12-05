import TwoAxisHelicoid.PaperSparsePhysicalSlabsWithRotatingNormalsSelectTheUniqueHeightAxisAndItsExactDoublePole
import TwoAxisHelicoid.PaperRotationHeightAlignment
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric Topology Function Matrix
open scoped Topology Matrix Manifold ContDiff RealInnerProductSpace

/-- Realize the chosen height axis by an actual determinant-one linear
isometry with exactly that pulled-back vertical unit vector. -/
theorem paper_proper_rotation_with_prescribed_physical_height_axis (a : E3) (unit : ‖a‖=1) :
    ∃ R : E3 ≃ₗᵢ[ℝ] E3, paperRotationDeterminant R=1 ∧ R.symm e3=a := by
  obtain ⟨T,orth,orientation,last⟩ := disk_frame_with_prescribed_halfspace a unit
  let L := paperCartesianCoordinates.trans (T.trans paperCartesianCoordinates.symm)
  have ip (u v : E3) : inner ℝ (L u) (L v)=inner ℝ u v := by
    change inner ℝ (coordinateToEuclidean (T (WithLp.ofLp u))) (coordinateToEuclidean (T (WithLp.ofLp v)))=
      inner ℝ (coordinateToEuclidean (WithLp.ofLp u)) (coordinateToEuclidean (WithLp.ofLp v))
    rw [disk_cartesian_inner,disk_cartesian_inner,orth]
  let R : E3 ≃ₗᵢ[ℝ] E3 := { toLinearEquiv:=L.toLinearEquiv, norm_map':=fun x=>
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by change ‖L x‖ ^ 2 = ‖x‖ ^ 2; simpa only [real_inner_self_eq_norm_sq] using ip x x) }
  have same : (paperRotationCoordinates R).toLinearEquiv.toLinearMap=T.toLinearEquiv.toLinearMap := by ext x; rfl
  let u : Fin 3 → ℝ := ![0,0,1]
  let v : Fin 3 → ℝ := ![1,0,0]
  let w : Fin 3 → ℝ := ![0,1,0]
  have volume : u ⬝ᵥ (v ⨯₃ w)=1 := by norm_num [u,v,w,cross_apply,vec3_dotProduct]
  have det := spatial_triple_product_map T.toLinearEquiv.toLinearMap u v w
  change T u ⬝ᵥ (T v ⨯₃ T w)=(u ⬝ᵥ (v ⨯₃ w))*(LinearMap.toMatrix' T.toLinearEquiv.toLinearMap).det at det
  rw [orientation,orth,volume,one_mul] at det
  refine ⟨R,by simpa only [paperRotationDeterminant,same] using det.symm,?_⟩
  have align (x : E3) : inner ℝ x (R.symm e3)=inner ℝ x a := by
    rw [←R.inner_map_map x (R.symm e3),R.apply_symm_apply,inner_e3]
    exact last (WithLp.ofLp x)
  exact ext_inner_left ℝ align

/-- For the selected proper rotation, the literal height coefficient on the
original surface and its prescribed oriented end charts has its double pole.
All slab measurements still use the original spatial inclusion. -/
theorem sparse_physical_affine_slabs_select_a_proper_rotation_with_a_genuine_paper_height_double_pole
    {M : Set E3} (raw : IsEmbeddedMinimalPuncturedTorus M) {N : E3 → E3}
    (normal : IsGeometricUnitNormalField M N) {S : ChartedSpace ℂ M} (hS : IsComplexStructureOf M N S) :
    letI := S
    ∀ (E : PuncturedComplexEnd M), E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M →
    ∀ C>0, (∀ ε>0, ∃ r∈Ioo (0:ℝ) ε, ∃ a:E3, ‖a‖=1 ∧ ∃ c:ℝ, ∀ z:ℂ, ‖z‖=r →
      |inner ℝ a (E.coord.symm z:E3)-c|≤C/r) →
    ∃ R : E3 ≃ₗᵢ[ℝ] E3, paperRotationDeterminant R=1 ∧ ∀ D : PuncturedComplexEnd M,
      D.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M →
      let height := fun z => paperHeightDifferentialAmbient (R (N (D.coord.symm z)))
        (R (fderiv ℝ (fun w => (D.coord.symm w:E3)) z 1))
      MeromorphicAt height 0 ∧ meromorphicOrderAt height 0=((-2:ℤ):WithTop ℤ) ∧
      ∀ b:E3, MeromorphicAt (paperChartDirectionalHeight N D.coord b) 0 → cross3 (R.symm e3) b=0 := by
  let _ := S
  intro E he C cp slabs
  obtain ⟨a,unit,_,charts⟩ := sparse_physical_slabs_with_variable_normals_select_a_unique_height_axis_of_exact_order_minus_two raw normal hS E he C cp slabs
  obtain ⟨R,proper,align⟩ := paper_proper_rotation_with_prescribed_physical_height_axis a unit
  refine ⟨R,proper,?_⟩
  intro D hd height
  have eq : height=paperChartDirectionalHeight N D.coord a := by
    funext z
    simp only [height,paperDirectionalHodgeForm_rotation R proper,align,paperChartDirectionalHeight]
  rw [eq,align]
  exact ⟨(charts D hd).1,(charts D hd).2.1,(charts D hd).2.2.1⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_proper_rotation_with_prescribed_physical_height_axis
#print axioms TwoAxisHelicoid.Paper.sparse_physical_affine_slabs_select_a_proper_rotation_with_a_genuine_paper_height_double_pole
