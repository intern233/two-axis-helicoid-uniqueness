import TwoAxisHelicoid.PaperAnyTwoSpatialPathsFollowingActualCommonFilterLimitDiskGermsWithLocallyInjectiveProjectionAndStartingAtTheSamePointAgreeEverywhere
import TwoAxisHelicoid.PaperEveryExteriorLipschitzPathLiftsOnTheSameUltrafilterToAContinuousStrictInteriorSpatialTrackWithAUniformPositiveMarginForItAndAllTheOriginalLifts
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology ContDiff unitInterval
/-- The spatial lift is canonical within the class of paths that follow
genuine limit-disk germs. It is obtained by same-filter uniform convergence
from the original material and depends only on the initial spatial point. -/
theorem each_exterior_lipschitz_path_from_an_actual_strict_secondary_slab_point_has_a_unique_spatial_lift_following_genuine_limit_disk_germs_independently_of_approximating_marks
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
      ∀x∈L,P x=P (γ 0) → H x∈Ioo (H lo) (H hi) → ∃F:I→E3,∃f:ℕ→I→s.carrier,∃a₀>0,
        Continuous F ∧ F 0=x ∧ (∀u v,dist (F u) (F v)≤(4*C)*dist u v) ∧
        (∀u,F u∈L ∧ P (F u)=P (γ u) ∧ H (F u)∈Ioo (H lo+a₀) (H hi-a₀)) ∧
        FollowsActualProjectedLimitDiskGerms s p b D.l P F ∧
        (∀ G : I → E3, Continuous G → G 0 = x → (∀u,P (G u)=P (γ u)) →
          FollowsActualProjectedLimitDiskGerms s p b D.l P G → G = F) ∧
        TendstoUniformly (fun i u=>Z i (f i u)) F (D.l:Filter ℕ) ∧
        ∀ᶠ i in (D.l:Filter ℕ),Continuous (f i) ∧ (∀u,P (Z i (f i u))=P (γ u) ∧
          H (Z i (f i u))∈Ioo (H lo+a₀) (H hi-a₀) ∧ f i u∈OriginalProjectionChartRegion (P ∘ Z i)) ∧
          ∀u v,dist (Z i (f i u)) (Z i (f i v))≤(4*C)*dist u v := by
  intro o b Y Z S H P L here lo low hi high ordered
  obtain ⟨R,Rp,track⟩:=every_exterior_lipschitz_path_has_a_uniform_original_material_limit_through_each_strict_interior_trace_point_with_one_positive_margin_from_both_singular_planes_throughout
    D nz wh flat normal p tp tz here lo low hi high ordered
  obtain ⟨r,rp,disks⟩:=every_strict_interior_material_mark_over_the_exterior_of_a_secondary_slab_is_the_actual_original_center_of_a_genuine_uniformly_projected_analytic_plaque
    D nz wh flat normal p tp tz here lo low hi high ordered
  refine ⟨max R (8*r),Rp.trans_le (le_max_left _ _),?_⟩
  intro γ cγ reg C cp speed x xin proj inside
  obtain ⟨f,F,a₀,ap,cf,F0,lip,trace,uniform,law⟩:=track γ cγ (fun u=>⟨(reg u).1,(le_max_left _ _).trans_lt (reg u).2⟩) C cp speed x xin proj inside
  have bp(i:ℕ):0<b i:=div_pos (D.marks.positive i) (tp i)
  have cv(u:I):Tendsto (fun i=>Z i (f i u)) (D.l:Filter ℕ) (𝓝 (F u)):=Metric.tendsto_nhds.mpr fun ε ep=>
    (Metric.tendstoUniformly_iff.mp uniform ε ep).mono fun _ h=>(dist_comm _ _).trans_lt (h u)
  have follows:FollowsActualProjectedLimitDiskGerms s p b D.l P F:=by
    intro u
    obtain ⟨_,pr,band⟩:=trace u
    have slab:H (F u)∈Ioo (H lo) (H hi):=by constructor <;> linarith only [band.1,band.2,ap]
    obtain ⟨Q,q0,seed,d,dp,ds,m,mp,chords⟩:=disks (γ u) (reg u).1 ((le_max_right _ _).trans_lt (reg u).2) (F u) pr slab (fun i=>f i u) (cv u)
    refine ⟨Q,q0,Q.the_germ_of_a_pointwise_limit_of_true_original_material_lifts_is_contained_in_the_exact_analytic_disk_germ_at_its_own_center bp flat.1 dp ds mp (P ∘ γ) (P.continuous.comp cγ) f F u chords ?_ cv,d,dp,?_⟩
    · filter_upwards [seed,law] with i center ⟨cont,along,_⟩
      exact ⟨center,cont,fun v=>(along v).1⟩
    · intro a ha b hb eq
      have h:=chords a (ball_subset_closedBall ha) b (ball_subset_closedBall hb)
      change P (coordinateToEuclidean (Q.position a))=P (coordinateToEuclidean (Q.position b)) at eq
      rw [eq,dist_self] at h
      by_contra ne
      exact (mul_pos mp (dist_pos.mpr ne)).not_ge h
  refine ⟨F,f,a₀,ap,cf,F0,lip,trace,follows,?_,uniform,law⟩
  intro G cG start projection regular
  exact two_paths_following_true_centered_limit_disk_germs_with_locally_injective_projection_agree_if_they_have_the_same_projection_and_one_common_value
    bp cG cf regular follows (fun u=>(projection u).trans (trace u).2.1.symm) (start.trans F0.symm)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.each_exterior_lipschitz_path_from_an_actual_strict_secondary_slab_point_has_a_unique_spatial_lift_following_genuine_limit_disk_germs_independently_of_approximating_marks
