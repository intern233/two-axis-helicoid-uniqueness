import TwoAxisHelicoid.PaperAUniformlySmallHeightDerivativeOnAllUnitTangentsForcesTheTrueUnitNormalToBeQuantitativelyTransverse
import TwoAxisHelicoid.PaperEveryNearFaceStrictSlabLimitDiskWithUniformSpatialChordsGeneratesTrueProjectedOriginalMaterialSectionsEntirelyInAnArbitrarilyThinStrictInteriorBand
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology ContDiff
/-- The exterior aperture applies to all original sheets over every
compact projection window, simultaneously for the whole height slab. -/
theorem over_all_compact_windows_of_the_exterior_of_a_fixed_height_slab_every_original_sheet_has_uniformly_small_axial_height_on_its_material_unit_tangents
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {w n:E3}(nz:w≠0)(wh:inner ℝ w n=0)(flat:IsFlatBlowdownPlane D.atlas n 0)
    {ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    (p:ℕ→s.carrier){t:ℕ→ℝ}(tp:∀i,0<t i)(tz:Tendsto t (D.l:Filter ℕ) (𝓝 0)):
    let o:=fun i=>a i • coordinateToEuclidean (s.position (p i))
    let b:=fun i=>a i/t i
    let Y:=fun i=>centeredCurvatureDilation s.position (p i) (b i)
    let Z:=fun i q=>coordinateToEuclidean (Y i q)
    let S:=ActualSecondaryCurvatureConcentrations s a t o (D.l:Filter ℕ)
    let H:=fun y:E3=>inner ℝ n y
    let P:=concentrationPlaneProjection flat.1
    let N:=ν ∘ coordinateToEuclidean ∘ s.position
    Tendsto o (D.l:Filter ℕ) (𝓝 w) → ∀ε>0,∃A>0,∀z∈S,∀W>0,∀K:Set E3,IsCompact K →
      (∀y∈K,H y=H z ∧ A*W<dist (P z) (P y)) →
      ∀ᶠ i in (D.l:Filter ℕ),∀y∈K,∀q:s.carrier,P (Z i q)=P y → |H (Z i q)-H z|≤W →
        ∀u:normalReferencePlane (N q),‖u‖=1 → |inner ℝ n (u:E3)|<ε := by
  intro o b Y Z S H P N here ε ep
  obtain ⟨d,dp,_,tangents⟩:=every_original_unit_tangent_has_arbitrarily_small_primary_normal_height_component_in_a_sufficiently_thin_cone_over_each_genuine_secondary_singular_plane
    D nz wh flat normal p tp tz here ε ep
  refine ⟨32/d,div_pos (by norm_num) dp,?_⟩
  intro z zs W wp K compact far
  let r:=4*W/d
  have rp:0<r:=div_pos (mul_pos (by norm_num) wp) dp
  have dr:d*r=4*W:=by dsimp only [r];field_simp
  have ar:8*r=32/d*W:=by dsimp only [r];ring
  let U:=fun y:K=>ball y.val W
  obtain ⟨m,cover⟩:=compact.elim_finite_subcover U (fun _=>isOpen_ball) (fun y hy=>mem_iUnion.mpr ⟨⟨y,hy⟩,mem_ball_self wp⟩)
  have all:∀ᶠ i in (D.l:Filter ℕ),∀y∈m,∀q:s.carrier,dist (Z i q) y.val<d*r →
      ∀u:normalReferencePlane (N q),‖u‖=1 → |inner ℝ n (u:E3)|<ε:=
    (eventually_all_finset m).mpr fun y _=>tangents z zs y.val (far _ y.property).1 r rp
      (ar ▸ (far _ y.property).2)
  filter_upwards [all] with i ctrl
  intro y hy q proj slab
  obtain ⟨k,kh⟩:=mem_iUnion.mp (cover hy)
  obtain ⟨km,near⟩:=mem_iUnion.mp kh
  have distY:=the_distance_between_two_spatial_samples_is_at_most_their_orthogonal_projected_chord_plus_their_absolute_height_difference flat.1 (Z i q) y
  change dist (Z i q) y≤dist (P (Z i q)) (P y)+|H (Z i q)-H y| at distY
  rw [proj,dist_self,zero_add,(far y hy).1] at distY
  apply ctrl k km q
  have close:dist y k.val<W:=near
  rw [dr]
  linarith only [dist_triangle (Z i q) y k.val,distY,slab,close,wp]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.over_all_compact_windows_of_the_exterior_of_a_fixed_height_slab_every_original_sheet_has_uniformly_small_axial_height_on_its_material_unit_tangents
