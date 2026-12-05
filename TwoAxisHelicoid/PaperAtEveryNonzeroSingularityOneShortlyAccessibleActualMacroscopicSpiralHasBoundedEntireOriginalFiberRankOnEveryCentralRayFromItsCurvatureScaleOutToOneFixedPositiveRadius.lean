import TwoAxisHelicoid.PaperAnySampleNearASpecifiedNonzeroSingularityReachesOneGenuineMacroscopicCMSpiralWhoseEveryIndividualTurnGapFiberHasUniformlyBoundedRankAmongAllOriginalMaterialInAFixedPhysicalWindow
import TwoAxisHelicoid.PaperEveryOriginalMaterialHitInOneSpecifiedOpenGapOfAGenuineCapturedSpiralLiesWithinFourTimesThatRayRadiusOfItsActualCurvatureCore
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace Matrix Manifold
open scoped Matrix Topology RealInnerProductSpace ContDiff Manifold
theorem near_any_specified_nonzero_singularity_one_shortly_accessible_cm_spiral_has_bounded_full_original_fiber_rank_on_every_central_ray_from_its_curvature_scale_up_to_a_fixed_positive_radius
    (s:PaperSurface){a:ℕ→ℝ}(ap:∀i,0<a i)(shr:Tendsto a atTop (𝓝 0))
    (z:E3)(nz:z≠0)
    (sing:∀V∈𝓝 z,∀K:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
        K<surfaceCurvatureScale (fun w=>a i • s.position w) p)
    {n:ℕ}(turns:24≤n){η:ℝ}(ηp:0<η):
    let X:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
    let κ:=fun i=>surfaceCurvatureScale (fun w=>a i • s.position w)
    ∃σ R C D C₃ r₀ M:ℝ,0<σ ∧ σ≤η ∧ 0<R ∧ 1≤C ∧ 8≤D ∧ 0<C₃ ∧ 0<r₀ ∧ 0<M ∧
      ∀θ>0,∀H:ℝ,∃h>0,∀ᶠ i in atTop,∀p:s.carrier,X i p∈ball z h →
        ∃q:s.carrier,HasShortPhysicalPath (X i) p q θ ∧ H<κ i q ∧ 0<κ i q ∧ C/κ i q<r₀/2 ∧
        ∃w:OriginalCapturedSpiralGapWitness s (a i) q (C/κ i q) R n σ C D C₃,
          let Z:=fun p=>w.band.frame (a i • s.position p-a i • s.position q)
          let u:=fun x:ℝ×ℝ=>w.band.u ((Real.log x.1:ℂ)+(x.2:ℂ)*I)
          ∀r∈Ioc ((3/4:ℝ)*(C/κ i q)) r₀,∀φ∈Ioo (w.graph.α+Real.pi/2) (w.graph.α+2*Real.pi*((n-1:ℕ):ℝ)-Real.pi/2),
            ∀{m:ℕ}(b:Fin m→ℝ),Injective b →
            (∀j,u (r,φ+2*Real.pi)<b j ∧ b j<u (r,φ) ∧ ∃v:s.carrier,Z v=otherHalfBandMap (r,φ,b j)) → (m:ℝ)≤M:=by
  intro X κ
  obtain ⟨σ,R,C,D,C₃,δ,M,sp,sη,slim,prod,rp,c1,d8,c3,δp,mp,all⟩:=every_sample_near_a_genuine_nonzero_singularity_reaches_one_actual_macroscopic_cm_spiral_having_a_uniform_rank_bound_on_all_original_material_in_every_turn_gap_fiber_inside_a_fixed_physical_window s ap shr z nz sing turns ηp
  have cp:0<C:=zero_lt_one.trans_le c1
  have dp:0<D:=by linarith
  let r₀:=min (δ/8) ((7/48:ℝ)*R/D)
  have pos:0<r₀:=lt_min (by positivity) (by positivity)
  have outer:r₀<(7/24:ℝ)*R/D:=by
    apply (min_le_right _ _).trans_lt
    exact (div_lt_div_iff_of_pos_right dp).mpr (mul_lt_mul_of_pos_right (by norm_num) rp)
  refine ⟨σ,R,C,D,C₃,r₀,M,sp,sη,rp,c1,d8,c3,pos,mp,?_⟩
  intro θ ep H
  obtain ⟨h,hp,cores⟩:=all θ ep (max H (2*C/r₀))
  refine ⟨h,hp,?_⟩
  filter_upwards [cores] with i pick p near
  obtain ⟨q,path,large,kp,close,fits,w,_,rank⟩:=pick p near
  have short:C/κ i q<r₀/2:=by
    have big:2*C<κ i q*r₀:=(div_lt_iff₀ pos).mp ((le_max_right _ _).trans_lt large)
    exact (div_lt_iff₀ kp).mpr (by linarith only [big,mul_comm (κ i q) r₀])
  refine ⟨q,path,(le_max_left _ _).trans_lt large,kp,short,w,?_⟩
  intro Z u r rr φ angle m b inj fiber
  have strip:(r,φ)∈otherHalfBandStrip ((3/4:ℝ)*(C/κ i q)) ((7/24:ℝ)*R/D) (w.graph.α+Real.pi/2) (w.graph.α+2*Real.pi*((n-1:ℕ):ℝ)-Real.pi/2):=⟨⟨rr.1,rr.2.trans_lt outer⟩,angle⟩
  apply rank (r,φ) strip b inj
  intro j
  obtain ⟨lo,hi,v,hv⟩:=fiber j
  have distb:dist (X i v) (X i q)≤4*r:=any_material_hit_whose_height_lies_between_one_prescribed_pair_of_genuine_disk_spiral_turns_is_at_most_four_projected_radii_from_the_same_curvature_core w turns sp slim prod d8 fits (r,φ) strip (b j) lo hi v hv
  have cap:4*r≤δ/2:=by linarith only [rr.2,min_le_left (δ/8) ((7/48:ℝ)*R/D)]
  have located:X i v∈ball z δ:=mem_ball.mpr (by linarith only [dist_triangle (X i v) (X i q) z,distb,cap,close])
  exact ⟨lo,hi,v,located,hv⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.near_any_specified_nonzero_singularity_one_shortly_accessible_cm_spiral_has_bounded_full_original_fiber_rank_on_every_central_ray_from_its_curvature_scale_up_to_a_fixed_positive_radius
