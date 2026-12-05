import TwoAxisHelicoid.PaperRawEndLimit
import TwoAxisHelicoid.PaperEachCompactDiskOfAnyCompletelyRegularFlatPlaneOfAnArbitraryUnmarkedRawAtlasHasUniformTrueOriginalTransverseSections
import TwoAxisHelicoid.PaperOneRegularPhysicalLiftForcesUniquenessOnTheEntireConnectedParameterSet
import TwoAxisHelicoid.PaperRawImageUnitNormal
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- A single regular affine disk blocks the actual component containing a
fixed point. The singular set and material geometry outside that disk can be
arbitrary. -/
theorem RawEndLimit.a_regular_finite_disk_in_a_true_flat_plane_prevents_the_original_core_component_of_its_ball_from_crossing_that_height
    {s:PaperSurface}{a:ℕ→ℝ}(D:RawEndLimit s a)(core:s.carrier)
    {m:E3}{c:ℝ}(flat:IsFlatBlowdownPlane D.atlas m c)(cp:0<c)
    {B:ℝ}(bp:0<B)(reg:∀z:ℂ,‖z‖≤B→c • m+concentrationPlaneInclusion flat.1 z∉D.P){δ:ℝ}(dp:0<δ):
    let X:=coordinateToEuclidean ∘ s.position
    let Y:=fun i (q:s.carrier)=>a i • X q
    ∀ᶠ i in (D.l:Filter ℕ),∀q∈connectedComponentIn ((Y i) ⁻¹' ball 0 B) core,inner ℝ (Y i q) m<c+δ := by
  intro X Y
  obtain ⟨N,normal⟩:=raw_punctured_torus_has_geometric_unit_normal (show IsEmbeddedMinimalPuncturedTorus s.image from ⟨s,rfl⟩)
  obtain ⟨nc,unit,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  let _ :T2Space s.carrier:=s.closedEmbedding.isEmbedding.t2Space
  let P:=concentrationPlaneProjection flat.1
  let J:=concentrationPlaneInclusion flat.1
  have proj(v:E3):J (P v)=v-inner ℝ v m • m:=by
    change (((normalReferencePlaneCoordinates flat.1) ((normalReferencePlaneCoordinates flat.1).symm
      ((normalReferencePlane m).orthogonalProjectionOnto v)):normalReferencePlane m):E3)=_
    rw [LinearIsometryEquiv.apply_symm_apply,normalReferencePlane_projection flat.1,fixedNormalProjection_apply]
    rfl
  let ε:=min (c/4) (δ/2)
  have ep:0<ε:=lt_min (by positivity) (by positivity)
  have h0:Tendsto (fun i=>inner ℝ (Y i core) m) (D.l:Filter ℕ) (𝓝 0):=by
    simpa only [zero_smul,inner_zero_left] using ((D.shrinks.mono_left D.finer).smul_const (X core)).inner (𝕜:=ℝ) (tendsto_const_nhds (x:=m))
  have lc:=(the_original_physical_projection_is_a_local_homeomorphism_everywhere_its_normal_is_transverse s (N ∘ X) nc unit orth flat.1).2
  filter_upwards [each_regular_flat_disk_of_any_raw_atlas_has_an_actual_original_transverse_section_with_uniform_height_error s D.finer D.atlas D.regular D.hits D.outside normal flat bp reg ep,h0.eventually_lt_const (half_pos cp)] with i ⟨F,law⟩ coreLow
  intro q inCore
  let V:=connectedComponentIn ((Y i) ⁻¹' ball 0 B) core
  let _ :PreconnectedSpace V:=isPreconnected_iff_preconnectedSpace.mp isPreconnected_connectedComponentIn
  have ci:Continuous (Y i):=(coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous).const_smul (a i)
  let U:=closedBall (0:ℂ) B
  let π:C(V,U):=⟨fun v=>⟨P (Y i v.val),mem_closedBall_zero_iff.mpr (((concentrationPlaneProjection_properties flat.1).2.2.1 _).trans (mem_ball_zero_iff.mp (connectedComponentIn_subset ((Y i) ⁻¹' ball 0 B) core v.property)).le)⟩,
    (P.continuous.comp (ci.comp continuous_subtype_val)).subtype_mk _⟩
  let f:=F.comp π
  let g:C(V,s.carrier):=⟨Subtype.val,continuous_subtype_val⟩
  let h:=fun v:V=>inner ℝ (Y i (g v)) m-inner ℝ (Y i (f v)) m
  have hc:Continuous h:=((ci.comp g.continuous).inner continuous_const).sub ((ci.comp f.continuous).inner continuous_const)
  have same(v:V):P (Y i (f v))=P (Y i (g v)):=(law (π v)).1
  have eqProj(v:V):P (X (f v))=P (X (g v)):=by
    have h':=same v
    change P (a i • X (f v))=P (a i • X (g v)) at h'
    rw [map_smul,map_smul] at h'
    exact smul_right_injective ℂ (D.atlas.positive i).ne' h'
  let o:V:=⟨core,mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp ⟨q,inCore⟩)⟩
  let z:V:=⟨q,inCore⟩
  have low:h o<0:=by
    have bd:|inner ℝ (Y i (f o)) m-c|<ε:=(law (π o)).2.2
    change inner ℝ (Y i core) m-inner ℝ (Y i (f o)) m<0
    linarith only [coreLow,(abs_lt.mp bd).1,min_le_left (c/4) (δ/2),cp]
  by_contra! above
  have high:0≤h z:=by
    have bd:|inner ℝ (Y i (f z)) m-c|<ε:=(law (π z)).2.2
    change 0≤ inner ℝ (Y i q) m-inner ℝ (Y i (f z)) m
    linarith only [above,(abs_lt.mp bd).2,min_le_right (c/4) (δ/2),dp]
  obtain ⟨v,_,hit⟩:=isPreconnected_univ.intermediate_value (mem_univ o) (mem_univ z) hc.continuousOn (show 0∈Icc (h o) (h z) from ⟨low.le,high⟩)
  have height:inner ℝ (Y i (g v)) m=inner ℝ (Y i (f v)) m:=sub_eq_zero.mp hit
  have e:=congrArg J (same v)
  rw [proj,proj,height,sub_left_inj] at e
  have yi:Injective (Y i):=(smul_right_injective E3 (D.atlas.positive i).ne').comp (surfaceCartesianEquiv.symm.injective.comp s.closedEmbedding.injective)
  have agree:=one_regular_lift_determines_every_other_lift_on_a_connected_parameter_space (P ∘ X) lc f g (fun t=>(law (π t)).2.1) eqProj v (yi e)
  have zero:h o=0:=by dsimp only [h];rw [agree o,sub_self]
  exact low.ne zero
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.RawEndLimit.a_regular_finite_disk_in_a_true_flat_plane_prevents_the_original_core_component_of_its_ball_from_crossing_that_height
