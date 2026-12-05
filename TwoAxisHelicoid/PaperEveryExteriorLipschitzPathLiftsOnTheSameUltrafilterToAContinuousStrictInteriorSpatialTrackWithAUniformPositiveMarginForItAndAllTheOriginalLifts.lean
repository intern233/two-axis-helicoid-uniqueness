import TwoAxisHelicoid.PaperEveryExteriorInteriorPointOfTheActualSecondarySpatialSupportGeneratesAUniqueMaterialTrackAlongEachEntirePathWithBothEndpointLimitsInTheOpenSlab
import TwoAxisHelicoid.PaperThroughoutTheExteriorOfAnySecondarySlabEveryOriginalMaterialLiftOfALipschitzProjectedPathHasPhysicalSpeedAtMostFourTimesTheProjectedSpeed
import TwoAxisHelicoid.PaperUniformlyLipschitzTracksWithOneConvergingSeedOnACompactParameterSetHaveAUniformLimitOnTheSameUltrafilter
import TwoAxisHelicoid.PaperAlongEveryActualExteriorMaterialLiftFromAStrictInteriorSecondarySlabSeedTheSpatialLimitAtEveryTimeExistsOnTheOriginalUltrafilterAndIsStrictlyInterior
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology ContDiff unitInterval
/-- A Lipschitz path over the exterior lifts from each actual trace point
to a same-filter uniform limit of original material tracks. Both that
limit and every sufficiently large original track stay uniformly separated
from the two bounding singular planes. -/
theorem every_exterior_lipschitz_path_has_a_uniform_original_material_limit_through_each_strict_interior_trace_point_with_one_positive_margin_from_both_singular_planes_throughout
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
    let L:=materialSetTrace D.l (fun i=>range (Z i))
    Tendsto o (D.l:Filter ℕ) (𝓝 w) → ∀lo∈S,∀hi∈S,
    H lo<H hi →
    ∃R>0,∀γ:I→E3,Continuous γ → (∀u,H (γ u)=H lo ∧ R<dist (P lo) (P (γ u))) →
      ∀C:ℝ,0≤C → (∀u v:I,dist (P (γ u)) (P (γ v))≤C*dist u v) →
      ∀x∈L,P x=P (γ 0) → H x∈Ioo (H lo) (H hi) → ∃f:ℕ→I→s.carrier,∃F:I→E3,∃a₀>0,
        Continuous F ∧ F 0=x ∧ (∀u v,dist (F u) (F v)≤(4*C)*dist u v) ∧
        (∀u,F u∈L ∧ P (F u)=P (γ u) ∧ H (F u)∈Ioo (H lo+a₀) (H hi-a₀)) ∧
        TendstoUniformly (fun i u=>Z i (f i u)) F (D.l:Filter ℕ) ∧
        ∀ᶠ i in (D.l:Filter ℕ),Continuous (f i) ∧ (∀u,P (Z i (f i u))=P (γ u) ∧
          H (Z i (f i u))∈Ioo (H lo+a₀) (H hi-a₀) ∧ f i u∈OriginalProjectionChartRegion (P ∘ Z i)) ∧
          ∀u v,dist (Z i (f i u)) (Z i (f i v))≤(4*C)*dist u v := by
  classical
  intro o b Y Z S H P L here lo low hi high ordered
  obtain ⟨R,Rp,tracks⟩:=each_strict_interior_point_of_the_actual_secondary_spatial_trace_over_the_exterior_lifts_any_prescribed_path_with_both_material_endpoint_limits_strictly_in_the_slab
    D nz wh flat normal p tp tz here lo low hi high ordered
  obtain ⟨R',_,times⟩:=every_time_sample_of_any_continuous_original_lift_of_an_exterior_path_from_a_strict_slab_seed_converges_on_the_same_filter_to_a_strict_interior_material_trace_point
    D nz wh flat normal p tp tz here lo low hi high ordered
  obtain ⟨A,_,bounds⟩:=throughout_the_exterior_of_any_fixed_height_secondary_slab_all_original_material_lifts_have_physical_speed_at_most_four_times_the_projected_speed
    D nz wh flat normal p tp tz here
  let W:=H hi-H lo
  have wp:0<W:=sub_pos.mpr ordered
  let R₀:=max R (max R' (A*W))
  have one:R≤R₀:=le_max_left _ _
  have two:R'≤R₀:=(le_max_left _ _).trans (le_max_right _ _)
  have three:A*W≤R₀:=(le_max_right _ _).trans (le_max_right _ _)
  refine ⟨R₀,Rp.trans_le one,?_⟩
  intro γ cγ reg C cp sp x xin proj inside
  obtain ⟨q,_,_,_,cv,_,_,_,lifts⟩:=tracks γ cγ (fun u=>⟨(reg u).1,one.trans_lt (reg u).2⟩) x xin proj inside
  let Good:=fun i (f:I→s.carrier)=>Continuous f ∧ f 0=q i ∧ ∀u,P (Z i (f u))=P (γ u) ∧ H (Z i (f u))∈Ioo (H lo) (H hi) ∧ f u∈OriginalProjectionChartRegion (P ∘ Z i)
  have ex:∀ᶠ i in (D.l:Filter ℕ),∃f,Good i f:=by
    filter_upwards [lifts] with i ⟨f,cf,start,_,law,_⟩
    exact ⟨f,cf,start,law⟩
  let f:=fun i=>if h:∃f,Good i f then h.choose else fun _=>q i
  have good:∀ᶠ i in (D.l:Filter ℕ),Good i (f i):=by
    filter_upwards [ex] with i h
    dsimp only [f];rw [dite_eq_left h];exact h.choose_spec
  have velocity:∀ᶠ i in (D.l:Filter ℕ),∀u v:I,dist (Z i (f i u)) (Z i (f i v))≤(4*C)*dist u v:=by
    filter_upwards [bounds lo low W wp γ cγ (fun u=>⟨(reg u).1,three.trans_lt (reg u).2⟩) C sp,good] with i cap ⟨cf,_,law⟩
    apply cap _ cf
    intro u
    have h:=(law u).2.1
    exact ⟨(law u).1,by rw [abs_of_pos (sub_pos.mpr h.1)];exact sub_le_sub_right h.2.le _⟩
  have start:Tendsto (fun i=>Z i (f i 0)) (D.l:Filter ℕ) (𝓝 x):=cv.congr' (good.mono fun i h=>congrArg (Z i) h.2.1.symm)
  obtain ⟨F,cf,F0,lip,pointwise,uniform⟩:=uniformly_lipschitz_material_tracks_from_a_convergent_seed_have_a_uniform_limit_on_the_same_ultrafilter D.l (fun i u=>Z i (f i u)) 0 (mul_nonneg (by norm_num) cp) start velocity
  have ev:∀ᶠ i in (D.l:Filter ℕ),P (Z i (q i))=P (γ 0):=good.mono fun i h=>h.2.1 ▸ (h.2.2 0).1
  have trace(u:I):F u∈L ∧ P (F u)=P (γ u) ∧ H (F u)∈Ioo (H lo) (H hi):=by
    obtain ⟨v,vin,vp,vband,lim⟩:=times γ cγ (fun u=>⟨(reg u).1,two.trans_lt (reg u).2⟩) x proj inside q cv ev f
      (good.mono fun _ h=>⟨h.1,h.2.1,fun u=>(h.2.2 u).1⟩) u
    rw [tendsto_nhds_unique (pointwise u) lim]
    exact ⟨vin,vp,vband⟩
  let width:=fun u=>min (H (F u)-H lo) (H hi-H (F u))
  have ch:Continuous H:=continuous_const.inner continuous_id
  have cw:Continuous width:=Continuous.inf ((ch.comp cf).sub continuous_const) (continuous_const.sub (ch.comp cf))
  obtain ⟨u₀,_,least⟩:=isCompact_univ.exists_isMinOn (univ_nonempty:(univ:Set I).Nonempty) cw.continuousOn
  have positive:0<width u₀:=lt_min (sub_pos.mpr (trace u₀).2.2.1) (sub_pos.mpr (trace u₀).2.2.2)
  let δ:=width u₀/4
  have dp:0<δ:=div_pos positive (by norm_num)
  have guard(u:I):H (F u)∈Ioo (H lo+2*δ) (H hi-2*δ):=by
    have a:width u₀≤H (F u)-H lo:=(least (mem_univ u)).trans (min_le_left _ _)
    have b:width u₀≤H hi-H (F u):=(least (mem_univ u)).trans (min_le_right _ _)
    constructor <;> dsimp only [δ] <;> linarith only [a,b,positive]
  refine ⟨f,F,δ,dp,cf,F0,lip,?_,uniform,?_⟩
  · intro u
    exact ⟨(trace u).1,(trace u).2.1,by constructor <;> linarith only [(guard u).1,(guard u).2,dp]⟩
  filter_upwards [good,velocity,Metric.tendstoUniformly_iff.mp uniform δ dp] with i gf speed close
  refine ⟨gf.1,?_,speed⟩
  intro u
  obtain ⟨pr,_,gap⟩:=gf.2.2 u
  have small:|H (F u)-H (Z i (f i u))|<δ:=by
    change |inner ℝ n (F u)-inner ℝ n (Z i (f i u))|<δ
    rw [←inner_sub_right]
    exact ((abs_real_inner_le_norm _ _).trans_eq (by rw [flat.1,one_mul,dist_eq_norm])).trans_lt (close u)
  exact ⟨pr,by constructor <;> linarith only [(guard u).1,(guard u).2,(abs_lt.mp small).1,(abs_lt.mp small).2],gap⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_exterior_lipschitz_path_has_a_uniform_original_material_limit_through_each_strict_interior_trace_point_with_one_positive_margin_from_both_singular_planes_throughout
