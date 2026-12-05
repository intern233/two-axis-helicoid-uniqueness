import TwoAxisHelicoid.PaperAtEveryRegularPointOfAnIntermediateZoomAtAFirstMergerCurvatureCoreAllPlanarGermsHaveTheCommonNormalAndOccurExactlyAtTheTrueSingularHeights
import TwoAxisHelicoid.PaperMovingAnOriginalMaterialCenterByAConvergentVectorInTheSameDilationTranslatesItsActualMinimalDisksPlanarGermsAndEntireGenuineCurvatureConcentrationSet

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff

/-- A singularity anywhere in the secondary frame suffices. The new
material center realizing it can be used temporarily on exactly the
same filter, even when the original frame has a regular center. -/
theorem all_flat_germs_in_a_secondary_first_merger_zoom_with_any_actual_concentration_have_the_common_normal_and_occur_exactly_at_its_true_singular_heights
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {w n:E3}(nz:w≠0)(wh:inner ℝ w n=0)(flat:IsFlatBlowdownPlane D.atlas n 0)
    {N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    (q:ℕ→s.carrier){t:ℕ→ℝ}(tp:∀i,0<t i)(tz:Tendsto t (D.l:Filter ℕ) (𝓝 0)):
    let o:=fun i=>a i • coordinateToEuclidean (s.position (q i))
    let b:=fun i=>a i/t i
    let S:=ActualSecondaryCurvatureConcentrations s a t o (D.l:Filter ℕ)
    let H:=fun x:E3=>inner ℝ n x
    Tendsto o (D.l:Filter ℕ) (𝓝 w) → S.Nonempty →
    ∀x∉S,
      (∀m:E3,‖m‖=1→HasCenteredOriginalFlatGerm s q b D.l m (inner ℝ m x) x→
        (n=m ∨ n= -m) ∧ H x∈H '' S) ∧
      (H x∈H '' S→HasCenteredOriginalFlatGerm s q b D.l n (H x) x) := by
  intro o b S H ow ⟨d,ds⟩
  obtain ⟨p,shift,high,_⟩:=every_true_curvature_concentration_of_a_moving_secondary_zoom_is_realized_on_the_same_filter_by_actual_cores_with_growing_original_intrinsic_control s core D.finer D.marks.positive (Eventually.of_forall tp) ds
  let c:=fun i=>a i • coordinateToEuclidean (s.position (p i))
  let v:=fun i=>(t i)⁻¹ • (c i-o i)
  change Tendsto v (D.l:Filter ℕ) (𝓝 d) at shift
  have physical(i:ℕ):coordinateToEuclidean (centeredCurvatureDilation s.position (q i) (b i) (p i))=v i:=by
    dsimp only [centeredCurvatureDilation,b,v,c,o]
    rw [map_smul,map_sub,←smul_sub,smul_smul,div_eq_inv_mul]
  have cc:Tendsto c (D.l:Filter ℕ) (𝓝 w):=by
    have cv:Tendsto (fun i=>o i+t i • v i) (D.l:Filter ℕ) (𝓝 w):=by simpa only [zero_smul,add_zero] using ow.add (tz.smul shift)
    exact cv.congr' (.of_forall fun i=>by dsimp only [v];rw [smul_smul,mul_inv_cancel₀ (tp i).ne',one_smul];abel)
  have cl:=all_flat_germs_at_regular_points_of_an_intermediate_first_merger_zoom_are_horizontal_and_occur_exactly_at_its_actual_singular_heights D nz wh flat normal p tp tz cc high
  have back{z:E3}(yes:z∈ActualSecondaryCurvatureConcentrations s a t c (D.l:Filter ℕ)):z+d∈S:=every_true_secondary_curvature_concentration_translates_back_to_the_old_center_on_the_same_filter s a t o c (D.l:Filter ℕ) shift yes
  intro x reg
  have free:x-d∉ActualSecondaryCurvatureConcentrations s a t c (D.l:Filter ℕ):=fun yes=>reg (by simpa only [sub_add_cancel] using back yes)
  constructor
  · intro m mu germ
    have moved:=a_convergent_change_of_material_center_translates_every_actual_common_filter_flat_germ (shift.congr' (.of_forall fun i=>(physical i).symm)) germ
    rw [←inner_sub_right] at moved
    obtain ⟨orientation,z,atZ,hz⟩:=(cl (x-d) free).1 m mu moved
    refine ⟨orientation,z+d,back atZ,?_⟩
    change inner ℝ n (z+d)=inner ℝ n x
    change inner ℝ n z=inner ℝ n (x-d) at hz
    rw [inner_add_right,hz,inner_sub_right]
    abel
  · rintro ⟨z,zs,eq⟩
    rw [←eq]
    exact at_every_actual_secondary_curvature_singularity_of_a_first_merger_genuine_horizontal_minimal_limit_germs_fill_its_whole_punctured_affine_plane D nz wh flat normal q tp tz ow z zs x eq.symm (fun same=>reg (same ▸ zs))

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.all_flat_germs_in_a_secondary_first_merger_zoom_with_any_actual_concentration_have_the_common_normal_and_occur_exactly_at_its_true_singular_heights
