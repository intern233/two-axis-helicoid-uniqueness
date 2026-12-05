import TwoAxisHelicoid.PaperARegularLeafBetweenTwoConsecutiveGenuineSecondarySingularLevelsStaysInThatSameSlabHasNonconstantHeightAndCanAccumulateAtNoSingularPointOtherThanTheTwoFacePunctures
import TwoAxisHelicoid.PaperChangingTheActualMaterialCenterOfAGenuineSecondaryLimitDiskByAConvergingSpatialDisplacementTranslatesEveryParameterValueAndPreservesAllFirstDerivatives
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Metric
open scoped Topology
theorem original_secondary_physical_coordinates_are_exactly_the_rescaled_difference_from_the_mark
    (s:PaperSurface)(c p:s.carrier)(a t:ℝ):
    coordinateToEuclidean (centeredCurvatureDilation s.position c (a/t) p)=
      t⁻¹ • (a • coordinateToEuclidean (s.position p)-a • coordinateToEuclidean (s.position c)):=by
  rw [centeredCurvatureDilation,map_smul,map_sub,←smul_sub,smul_smul,div_eq_inv_mul]
/-- Every singular mark is carried to the translated mark (and conversely)
under a converging change of material origin on the very same filter. -/
theorem changing_the_original_secondary_material_origin_by_a_converging_vector_translates_its_whole_true_curvature_singular_set
    {s:PaperSurface}{q p:ℕ→s.carrier}{a t:ℕ→ℝ}{l:Ultrafilter ℕ}{o:E3}
    (lim:Tendsto (fun i=>coordinateToEuclidean (centeredCurvatureDilation s.position (q i) (a i/t i) (p i))) (l:Filter ℕ) (𝓝 o)):
    ∀x:E3,x∈secondaryMaterialSingularSet s q a t l ↔ x-o∈secondaryMaterialSingularSet s p a t l:=by
  let X:=fun i (v:s.carrier)=>a i • coordinateToEuclidean (s.position v)
  let Z:=fun i v=>(t i)⁻¹ • (X i v-X i (q i))
  let Y:=fun i v=>(t i)⁻¹ • (X i v-X i (p i))
  let d:=fun i=>Z i (p i)
  have dl:Tendsto d (l:Filter ℕ) (𝓝 o):=lim.congr (fun i=>original_secondary_physical_coordinates_are_exactly_the_rescaled_difference_from_the_mark _ _ _ _ _)
  have id(i)(v):Y i v=Z i v-d i:=by
    dsimp only [Y,Z,d]
    rw [←smul_sub (t i)⁻¹ (X i v-X i (q i)) (X i (p i)-X i (q i))]
    exact congrArg (fun z:E3=>(t i)⁻¹ • z) (by abel)
  have back(i)(v):Z i v=Y i v+d i:=by rw [id];abel
  intro x
  constructor
  · intro hit ε ep K
    filter_upwards [hit (ε/2) (half_pos ep) K,Metric.tendsto_nhds.mp dl (ε/2) (half_pos ep)] with i ⟨v,near,big⟩ dc
    refine ⟨v,?_,big⟩
    change dist (Y i v) (x-o)<ε
    rw [id]
    have bound:dist (Z i v-d i) (x-o)≤dist (Z i v) x+dist (d i) o:=by simpa only [sub_eq_add_neg,dist_neg_neg] using dist_add_add_le (Z i v) (-d i) x (-o)
    change dist (Z i v) x<ε/2 at near
    linarith
  · intro hit ε ep K
    filter_upwards [hit (ε/2) (half_pos ep) K,Metric.tendsto_nhds.mp dl (ε/2) (half_pos ep)] with i ⟨v,near,big⟩ dc
    refine ⟨v,?_,big⟩
    change dist (Z i v) x<ε
    rw [back]
    have bound:dist (Y i v+d i) x≤dist (Y i v) (x-o)+dist (d i) o:=by simpa only [sub_add_cancel] using dist_add_add_le (Y i v) (d i) (x-o) o
    change dist (Y i v) (x-o)<ε/2 at near
    linarith
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.changing_the_original_secondary_material_origin_by_a_converging_vector_translates_its_whole_true_curvature_singular_set
