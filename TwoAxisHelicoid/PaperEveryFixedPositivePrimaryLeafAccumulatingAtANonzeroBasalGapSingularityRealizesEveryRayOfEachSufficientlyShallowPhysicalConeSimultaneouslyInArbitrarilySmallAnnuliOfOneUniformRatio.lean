import TwoAxisHelicoid.PaperEveryTrueShallowPrimaryLeafConeContactNearANonzeroCentralSingularityForcesAnActualIntersectionOfTheSameLeafWithEveryPolarRayOfAUniformlySmallerConeInOneControlledAnnulus
import TwoAxisHelicoid.PaperEveryPositiveNonflatPrimaryLeafAccumulatingAtATrueNonzeroSingularityFromABasalHeightGapHasActualPointsOnEachSufficientlyShallowConicalWallAccumulatingAtTheSameSingularity
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace

theorem on_every_fixed_positive_primary_leaf_accumulating_at_a_nonzero_basal_gap_singularity_each_sufficiently_shallow_physical_cone_has_all_its_rays_hit_simultaneously_in_arbitrarily_small_annuli_of_a_single_bounded_ratio
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a):
    ∃J>1,∃η>0,∀{n w:E3},w∈D.P → w≠0 → inner ℝ w n=0 → ∀flat:IsFlatBlowdownPlane D.atlas n 0,
      let P:=concentrationPlaneProjection flat.1
      ∀{y:E3},y∈D.L\D.P → (∀z∈D.atlas.leaf y,0< inner ℝ z n) → w∈closure (D.atlas.leaf y) →
      (∃H>0,∀c∈Ioo (0:ℝ) H,¬IsFlatBlowdownPlane D.atlas n c) →
      ∀δ∈Ioo (0:ℝ) η,∀R>0,∃ρ>0,J*ρ<R ∧
        ∀u:ℂ,‖u‖=1 → ∀d∈Icc δ (2*δ),∃q∈D.atlas.leaf y,∃r∈Icc ρ (J*ρ),P (q-w)=r • u ∧ inner ℝ (q-w) n=d*r:=by
  obtain ⟨m,mp,wall⟩:=every_fixed_positive_nonflat_gap_leaf_accumulating_at_a_nonzero_central_singularity_meets_every_sufficiently_shallow_cone_in_points_accumulating_at_that_same_singularity D
  obtain ⟨K,kp,J,jp,B,bp,η,ep,rays⟩:=any_low_conical_contact_of_a_nonflat_primary_leaf_near_a_nonzero_central_singularity_forces_true_intersections_with_every_single_ray_of_one_uniformly_shallower_cone_in_one_controlled_annulus D
  have k0:=zero_lt_one.trans kp
  have j0:=zero_lt_one.trans jp
  refine ⟨J,jp,min η (m/K),lt_min ep (div_pos mp k0),?_⟩
  intro n w ws nz plane flat P y yr pos approach height δ ds R Rp
  obtain ⟨H,hp,gap⟩:=height
  have normh(z:E3):inner ℝ z n≤dist z w:=by simpa only [inner_sub_left,plane,sub_zero,flat.1,mul_one,dist_eq_norm] using real_inner_le_norm (z-w) n
  have hpz(z:E3):inner ℝ (z-w) n=inner ℝ z n:=by rw [inner_sub_left,plane,sub_zero]
  have posApproach:w∈closure {z∈D.atlas.leaf y|0< inner ℝ z n ∧ ¬IsFlatBlowdownPlane D.atlas n (inner ℝ z n)}:=by
    rw [Metric.mem_closure_iff] at approach ⊢
    intro r rp
    obtain ⟨z,zm,zd⟩:=approach (min r H) (lt_min rp hp)
    have low:inner ℝ z n<H:=(normh z).trans_lt (by rw [dist_comm];exact zd.trans_le (min_le_right _ _))
    exact ⟨z,⟨zm,pos z zm,gap _ ⟨pos z zm,low⟩⟩,zd.trans_le (min_le_left _ _)⟩
  have dk:K*δ≤ m:=by have l:δ< m/K:=ds.2.trans_le (min_le_right _ _);simpa only [mul_comm] using ((lt_div_iff₀ k0).mp l).le
  have closureWall:=wall (K*δ) (mul_pos k0 ds.1) dk ws nz plane flat yr posApproach
  rw [Metric.mem_closure_iff] at closureWall
  let d:=min H (min (‖w‖/B) (R/J))
  have dp:0<d:=lt_min hp (lt_min (div_pos (norm_pos_iff.mpr nz) bp) (div_pos Rp j0))
  obtain ⟨z,mem,close⟩:=closureWall d dp
  rw [dist_comm] at close
  obtain ⟨zl,_,contact⟩:=mem
  let ρ:=‖P (z-w)‖
  have ρle:ρ≤dist z w:=(concentrationPlaneProjection_properties flat.1).2.2.1 _
  have positive:0< inner ℝ (z-w) n:=by rw [hpz];exact pos z zl
  have ρp:0<ρ:=pos_of_mul_pos_right (contact ▸ positive) (mul_pos k0 ds.1).le
  have near:B*ρ<‖w‖:=by
    have q:ρ<‖w‖/B:=(ρle.trans_lt close).trans_le ((min_le_right _ _).trans (min_le_left _ _))
    simpa only [mul_comm] using (lt_div_iff₀ bp).mp q
  have bound:J*ρ<R:=by
    have q:ρ<R/J:=(ρle.trans_lt close).trans_le ((min_le_right _ _).trans (min_le_right _ _))
    simpa only [mul_comm] using (lt_div_iff₀ j0).mp q
  have low:¬IsFlatBlowdownPlane D.atlas n (inner ℝ z n):=gap _ ⟨pos z zl,(normh z).trans_lt (close.trans_le (min_le_left _ _))⟩
  have same:D.atlas.leaf z=D.atlas.leaf y:=(D.atlas.leaf_eq_or_disjoint _ _).resolve_right fun dis=>Set.disjoint_left.mp dis (D.atlas.mem_leaf_self _) zl
  refine ⟨ρ,ρp,bound,?_⟩
  intro u un slope srange
  obtain ⟨q,ql,r,hr,coord,h⟩:=rays ws nz plane flat (D.atlas.leaf_subset_regular yr zl) low ρp near δ ⟨ds.1,ds.2.trans_le (min_le_left _ _)⟩ contact u un slope srange
  exact ⟨q,same ▸ ql,r,hr,coord,h⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.on_every_fixed_positive_primary_leaf_accumulating_at_a_nonzero_basal_gap_singularity_each_sufficiently_shallow_physical_cone_has_all_its_rays_hit_simultaneously_in_arbitrarily_small_annuli_of_a_single_bounded_ratio
