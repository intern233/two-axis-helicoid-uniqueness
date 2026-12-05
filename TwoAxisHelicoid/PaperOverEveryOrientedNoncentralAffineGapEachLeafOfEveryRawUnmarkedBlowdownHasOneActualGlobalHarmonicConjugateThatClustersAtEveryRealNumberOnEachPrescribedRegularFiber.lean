import TwoAxisHelicoid.PaperEveryDenseFamilyOfFiniteJointConjugateLabelsOfOneGenuineUnmarkedLeafOnANoncentralAffineFlatFaceGivesAllRealClusterValuesOnEveryRegularExactNormalFiber
import TwoAxisHelicoid.PaperEachUnmarkedOriginalLeafImmediatelyAboveAnyActualAffineFlatFaceHasOneGenuineGlobalEmbeddedHarmonicDiskWithDenseFiniteRegularJointHeightContactsOnThatFace
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology InnerProductSpace Complex
open scoped Topology RealInnerProductSpace ContDiff
/-- The physical surface, the embedded disk, and its conjugate are fixed
before a fiber or a target real value is selected. The normal may point
in either direction, and the open layer may be bounded or unbounded. -/
theorem RawEndLimit.over_any_noncentral_affine_gap_one_fixed_actual_leaf_and_one_global_holomorphic_height_revisit_every_real_conjugate_value_on_each_regular_exact_normal_fiber
    {s:PaperSurface}{a:ℕ→ℝ}(D:RawEndLimit s a)
    {n x:E3}{c:ℝ}(central:IsFlatBlowdownPlane D.atlas n 0)(flat:IsFlatBlowdownPlane D.atlas n c)(noncentral:c≠0)
    (xr:x∈D.L\D.P)(xp:c < inner ℝ x n)(gap:∀d∈Ioc c (inner ℝ x n),¬IsFlatBlowdownPlane D.atlas n d):
    let Λ:=D.atlas.leaf x
    let P:=concentrationPlaneProjection flat.1
    ∃(j:RiemannUnitDisk≃ₜΛ)(Z:ℂ→E3)(F:ℂ→ℂ)(φ:E3→ℝ),(∀w,(j w:E3)=Z (w:ℂ)) ∧
      Topology.IsEmbedding (fun v:complexUnitDisk=>Z (v:ℂ)) ∧ range (fun v:complexUnitDisk=>Z (v:ℂ))=Λ ∧
      (∀v∈complexUnitDisk,HarmonicAt Z v ∧ (inner ℝ (fderiv ℝ Z v 1) (fderiv ℝ Z v I)=0 ∧ ‖fderiv ℝ Z v 1‖=‖fderiv ℝ Z v I‖) ∧ Injective (fderiv ℝ Z v)) ∧
      AnalyticOnNhd ℂ F complexUnitDisk ∧ (∀v∈complexUnitDisk,(F v).re=inner ℝ n (Z v)-c ∧ (F v).im=φ (Z v)) ∧ ContinuousOn φ Λ ∧
      ∀v:ℝ,∀y∉D.P,inner ℝ y n=c→∃q:ℕ→E3,(∀i,q i∈Λ ∧ P (q i)=P y) ∧ Tendsto q atTop (𝓝 y) ∧ Tendsto (φ ∘ q) atTop (𝓝 v):=by
  intro Λ P
  obtain ⟨j,Z,F,eq,geo,an,realPart,full⟩:=D.on_each_leaf_immediately_above_an_arbitrary_affine_face_one_genuine_global_disk_and_one_holomorphic_height_have_dense_finite_regular_joint_contacts_on_that_face central flat xr xp gap
  obtain ⟨φ,emb,ran,im,cont,reach⟩:=D.a_dense_set_of_finite_regular_joint_contacts_on_a_noncentral_affine_face_gives_every_real_cluster_value_on_every_regular_exact_fiber_for_the_given_disk noncentral flat xr xp j Z F eq geo an realPart full
  let G:ℂ→ℂ:=fun z=>F z-(c:ℂ)
  refine ⟨j,Z,G,φ,eq,emb,ran,geo,fun z hz=>(an z hz).sub analyticAt_const,?_,cont,?_⟩
  · intro z hz
    simp only [G,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero,realPart z hz,im z hz,real_inner_comm n (Z z),and_self]
  · intro v y reg level
    exact reach v y reg ((real_inner_comm y n).trans level)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.RawEndLimit.over_any_noncentral_affine_gap_one_fixed_actual_leaf_and_one_global_holomorphic_height_revisit_every_real_conjugate_value_on_each_regular_exact_normal_fiber
