import TwoAxisHelicoid.PaperEveryRegularPointOfAnyTrueSecondarySingularPlaneHasUniformExactOriginalProjectionDisksThroughAllMaterialSeedsInItsEntireSufficientlyThinTube
import TwoAxisHelicoid.PaperOnEveryCompactStarShapedPatchOfFlatMaterialSeedWindowsTheUniformlyLowOriginalProjectionGraphCanBeChosenToPassThroughTheExactPrescribedMovingMaterialMark
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric InnerProductSpace
open scoped RealInnerProductSpace Topology ContDiff unitInterval
/-- Starting marks on either side of the face, including marks tending
to the face itself, lift one prescribed path all the way in the same
original material and in any given sufficiently thin two-sided tube. -/
theorem every_true_original_seed_close_to_the_start_of_any_path_in_a_punctured_secondary_singular_plane_has_a_regular_original_lift_uniformly_close_to_that_entire_planar_path
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {w n:E3}(nz:w≠0)(wh:inner ℝ w n=0)(flat:IsFlatBlowdownPlane D.atlas n 0)
    {ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    (p:ℕ→s.carrier){t:ℕ→ℝ}(tp:∀i,0<t i)(tz:Tendsto t (D.l:Filter ℕ) (𝓝 0)):
    let o:=fun i=>a i • coordinateToEuclidean (s.position (p i))
    let b:=fun i=>a i/t i
    let Z:=fun i q=>coordinateToEuclidean (centeredCurvatureDilation s.position (p i) (b i) q)
    let S:=ActualSecondaryCurvatureConcentrations s a t o (D.l:Filter ℕ)
    let H:=fun y:E3=>inner ℝ n y
    let P:=concentrationPlaneProjection flat.1
    Tendsto o (D.l:Filter ℕ) (𝓝 w) → ∀z∈S,∀γ:I→E3,Continuous γ → (∀u,H (γ u)=H z ∧ γ u≠z) →
    ∀ε>0,∃η>0,∀ᶠ i in (D.l:Filter ℕ),∀q:s.carrier,P (Z i q)=P (γ 0) → |H (Z i q)-H z|<η →
      ∃f:I→s.carrier,Continuous f ∧ f 0=q ∧ ∀u,P (Z i (f u))=P (γ u) ∧ dist (Z i (f u)) (γ u)<ε ∧
        f u∈OriginalProjectionChartRegion (P ∘ Z i) := by
  intro o b Z S H P here z zs γ cγ good ε ep
  let _:T2Space s.carrier:=s.closedEmbedding.isEmbedding.t2Space
  have bp(i:ℕ):0<b i:=div_pos (D.marks.positive i) (tp i)
  have emb(i:ℕ):IsEmbedding (Z i):=surfaceCartesianEquiv.symm.toHomeomorph.isEmbedding.comp
    (centeredCurvatureDilation_closedEmbedding s.closedEmbedding (p i) (bp i)).isEmbedding
  let plane:Set E3:={y|H y=H z}
  let U:=fun i=>OriginalProjectionChartRegion (P ∘ Z i)
  let hit:=fun i (w:E3)(a:ℝ)=>∃u∈U i,Z i u=w+a • n
  let β:C(I×Unit,E3):=⟨fun t=>γ t.1,cγ.comp continuous_fst⟩
  have disks:=at_each_punctured_point_of_each_genuine_secondary_singular_plane_all_original_material_seeds_in_one_low_window_have_uniform_exact_projected_disks_for_every_smaller_height_tolerance D nz wh flat normal p tp tz here z zs
  have closed:IsClosed plane:=isClosed_eq (continuous_const.inner continuous_id) continuous_const
  obtain ⟨δ,dp,paths⟩:=compact_path_families_in_a_regular_physical_region_have_uniform_seeded_height_continuation (D.l:Filter ℕ) β plane hit (fun t _=>(good t).1) closed
    (fun t _=>by obtain ⟨r,rp,d,sp,go⟩:=disks (γ t) (good t).1 (good t).2;exact uniform_projected_original_disks_at_all_low_seeds_give_compact_continuation_with_every_point_in_the_true_projection_chart_region (M:=s.carrier) (D.l:Filter ℕ) Z flat.1 (H z) (γ t) rp sp go (fun i=>(emb i).continuous)) ε ep
  obtain ⟨r,rp,d,dd,init⟩:=disks (γ 0) (good 0).1 (good 0).2
  obtain ⟨a₀,aq,initial⟩:=init 1 zero_lt_one
  let η:=min δ (min a₀ r)
  have dh:η≤δ:=min_le_left _ _
  have ah:η≤a₀:=(min_le_right _ _).trans (min_le_left _ _)
  have rh:η≤r:=(min_le_right _ _).trans (min_le_right _ _)
  refine ⟨η,lt_min dp (lt_min aq rp),?_⟩
  filter_upwards [paths,initial] with i acts lift
  intro q proj small
  let h:=H (Z i q)-H z
  have coord:Z i q=γ 0+h • n:=by
    have eq:=a_spatial_point_with_prescribed_projection_is_the_exact_normal_displacement_from_its_planar_foot flat.1 (Z i q) (γ 0) proj
    change Z i q=γ 0+(H (Z i q)-H (γ 0)) • n at eq
    rwa [(good 0).1] at eq
  have dist0:dist (Z i q) (γ 0)<r:=by
    rw [coord,dist_eq_norm,add_sub_cancel_left,norm_smul,flat.1,mul_one,Real.norm_eq_abs]
    exact small.trans_le rh
  obtain ⟨g,cg,g0,right⟩:=lift q dist0 (small.trans_le ah)
  have reg:q∈U i:=g0 ▸ an_exact_continuous_section_through_an_open_planar_disk_is_in_the_original_projection_chart_region (P ∘ Z i) isOpen_ball g cg (fun w hw=>(right w hw).1) (mem_ball_self dd)
  obtain ⟨b,b0,law⟩:=acts () h (small.trans_le dh) ⟨q,reg,coord⟩
  choose f chart atPoint using (fun t=>(law t).2)
  have cf:Continuous f:=(emb i).continuous_iff.mpr (by
    have ct:Continuous (fun t:I=>γ t+b t • n):=cγ.add (b.continuous.smul continuous_const)
    exact ct.congr (fun t=>(atPoint t).symm))
  refine ⟨f,cf,(emb i).injective ((atPoint 0).trans (by change γ 0+b 0 • n=Z i q;rw [b0,←coord])),?_⟩
  intro u
  have eq:Z i (f u)=γ u+b u • n:=atPoint u
  refine ⟨?_,?_,chart u⟩
  · rw [eq,P.map_add,P.map_smul,(concentrationPlaneProjection_properties flat.1).2.1,smul_zero,add_zero]
  · rw [eq,dist_eq_norm,add_sub_cancel_left,norm_smul,flat.1,mul_one,Real.norm_eq_abs]
    exact (law u).1
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_true_original_seed_close_to_the_start_of_any_path_in_a_punctured_secondary_singular_plane_has_a_regular_original_lift_uniformly_close_to_that_entire_planar_path
