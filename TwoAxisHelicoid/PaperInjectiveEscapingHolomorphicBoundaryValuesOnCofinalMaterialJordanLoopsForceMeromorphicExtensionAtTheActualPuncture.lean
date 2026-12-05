import TwoAxisHelicoid.PaperEveryIsolatedEssentialHolomorphicPunctureHasAnArbitrarilyLargeRegularValueWithInfinitelyManyPreimagesInEveryCollar
import TwoAxisHelicoid.PaperRegularHolomorphicFibersOnCompactPuncturedRegionsAreFiniteAndCountWithPositiveUnitLocalDegree
import TwoAxisHelicoid.PaperAHomeomorphicCapAcrossOneShrinkingMaterialBoundaryControlsEveryRegularHolomorphicFiberByTheFixedOuterDegree
import TwoAxisHelicoid.PrescribedPlanarSchoenflies
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Complex Function
open scoped Topology

/-- A holomorphic primitive which sends arbitrarily deep enclosing Jordan
loops to embedded loops escaping all compact sets must be meromorphic. The
material loops may have no regularity or concentric parametrization. -/
theorem injective_escaping_holomorphic_boundary_traces_on_shrinking_material_jordan_loops_force_meromorphic_extension_at_the_puncture
    {ι:Type*}{l:Filter ι}[l.NeBot]{R:ℝ}(pr:0<R)(F:ℂ→ℂ)
    (an:AnalyticOnNhd ℂ F {z:ℂ|0<‖z‖ ∧ ‖z‖<R})
    (U:ι→Set ℂ)(op:∀i,IsOpen (U i))(owns:∀i,(0:ℂ)∈U i)
    (sh:∀δ>0,∀ᶠ i in l,closure (U i)⊆ball 0 δ)
    (emb:∀ᶠ i in l,∃g:sphere (0:ℂ) 1→ℂ,IsEmbedding g ∧ range g=frontier (U i) ∧ IsEmbedding (F ∘ g))
    (escape:∀w:ℂ,∀ᶠ i in l,∀z∈frontier (U i),F z≠w):MeromorphicAt F 0:=by
  classical
  by_contra no
  let r:=R/2
  have rp:0<r:=half_pos pr
  have rt:r<R:=half_lt_self pr
  have rad:ContinuousOn F (sphere 0 r):=an.continuousOn.mono (by
    intro z hz
    have e:‖z‖=r:=mem_sphere_zero_iff_norm.mp hz
    exact ⟨e ▸ rp,e ▸ rt⟩)
  obtain ⟨B,bound⟩:=((isCompact_sphere (0:ℂ) r).image_of_continuousOn rad).isBounded.exists_norm_le
  obtain ⟨w,large,regular,many⟩:=an_isolated_essential_puncture_has_arbitrarily_large_regular_real_values_repeated_at_all_depths pr F an no B
  have bdy(z:ℂ)(hz:‖z‖=r):‖F z‖<‖w‖:=(bound _ ⟨z,mem_sphere_zero_iff_norm.mpr hz,rfl⟩).trans_lt large
  have out:HasOrientationCircleDegree (fun t=>planeOrientationDirection (F (r • orientationRay t)-w)) 0:=by
    apply circle_degree_small_perturbation (D:=fun _=>-w)
    · exact (rad.comp_continuous ((continuous_const (y:=r)).smul orientationRay_continuous)
        (fun t=>mem_sphere_zero_iff_norm.mpr (by simp [Real.norm_of_nonneg rp.le]))).sub continuous_const
    · exact continuous_const
    · exact orientationCircle_degree_const _
    · intro t
      simpa using bdy (r • orientationRay t) (by simp [Real.norm_of_nonneg rp.le])
  obtain ⟨p,pp,pt,pw⟩:=(many r rp).nonempty
  obtain ⟨q,qp,qt,qw⟩:=(many (min r ‖p‖) (lt_min rp pp)).nonempty
  have qp':‖q‖<‖p‖:=qt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have ne:q≠p:=fun e=>qp'.ne (congrArg norm e)
  let δ:=min r (min ‖p‖ ‖q‖)
  have dp:0<δ:=lt_min rp (lt_min pp qp)
  obtain ⟨i,inball,⟨g,eg,edge,ef⟩,avoid⟩:=( (sh δ dp).and (emb.and (escape w)) ).exists
  obtain ⟨H,agree⟩:=planar_schoenflies_between_parametrizations g (F ∘ g) eg ef
  have glue:EqOn H F (frontier (U i)):=by
    intro z hz
    rw [←edge] at hz
    obtain ⟨t,rfl⟩:=hz
    exact agree t
  let K:=closedBall (0:ℂ) r \ U i
  have ck:IsCompact K:=(isCompact_closedBall (0:ℂ) r).diff (op i)
  have valid:K⊆{z:ℂ|0<‖z‖ ∧ ‖z‖<R}:=by
    intro z hz
    exact ⟨norm_pos_iff.mpr (fun e=>hz.2 (e ▸ owns i)),(mem_closedBall_zero_iff.mp hz.1).trans_lt rt⟩
  obtain ⟨Z,zeros,orientation⟩:=regular_fibers_on_compact_analytic_material_regions_are_finite_with_positive_unit_winding K ck F w (an.mono valid)
    (fun z hz=>regular z (valid hz).1 (valid hz).2)
  have small:closure (U i)⊆ball 0 r:=inball.trans (ball_subset_ball (min_le_left _ _))
  have count:=the_outer_winding_plus_one_bounds_the_number_of_positive_fibers_outside_a_homeomorphically_capped_material_hole rp (U i) (op i) small F H w glue (an.continuousOn.mono valid) Z
    (fun p hp hu=>by simp only [zeros p,show p∈K from ⟨hp,hu⟩,true_and]) (fun z hz=>by
      obtain ⟨zk,zw⟩:=(zeros z).mp hz
      have strict:‖z‖<r:=(mem_closedBall_zero_iff.mp zk.1).lt_of_ne (fun eq=>(bdy z eq).ne (congrArg norm zw))
      refine ⟨strict,?_,orientation z hz⟩
      intro cl
      apply avoid z _ zw
      exact ⟨cl,fun int=>zk.2 (interior_subset int)⟩) out
  have each(z:ℂ)(normz:‖z‖<r)(dle:δ≤‖z‖)(zero:F z=w):z∈Z:=(zeros z).mpr
    ⟨⟨mem_closedBall_zero_iff.mpr normz.le,fun inc=>dle.not_gt (mem_ball_zero_iff.mp (inball (subset_closure inc)))⟩,zero⟩
  have pz:=each p (pt.trans_le (min_le_right _ _)) ((min_le_right _ _).trans (min_le_left _ _)) pw
  have qz:=each q (qt.trans_le ((min_le_right _ _).trans (min_le_left _ _))) ((min_le_right _ _).trans (min_le_right _ _)) qw
  have twice:=Finset.one_lt_card.mpr ⟨q,qz,p,pz,ne⟩
  omega

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.injective_escaping_holomorphic_boundary_traces_on_shrinking_material_jordan_loops_force_meromorphic_extension_at_the_puncture
