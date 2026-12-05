import TwoAxisHelicoid.PaperEveryNearbyMaterialSampleAtEveryNonzeroRawSingularityReachesOppositelyOrientedMacroscopicSheetsOnTheSameOriginalBlowupPair
import TwoAxisHelicoid.PaperAnOrthogonalOriginalCurvatureFrameIdentifiesPhysicalRadialVectorsAndTheTrueVerticalNormal
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex Matrix InnerProductSpace
open scoped Matrix Topology RealInnerProductSpace ContDiff Manifold

/-- Along a cofinal subsequence of the original scales, the same
macroscopic multigraph cores approach the prescribed singular point,
their inner radii collapse and their true frame normals converge. -/
theorem any_nonzero_singularity_of_any_original_shrinking_sequence_has_macroscopic_anchored_graphs_with_a_common_limiting_normal
    (s:PaperSurface){a:ℕ→ℝ}(ap:∀i,0<a i)(shr:Tendsto a atTop (𝓝 0))
    {z:E3}(nz:z≠0)
    (sing:∀V∈𝓝 z,∀K:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
        K<surfaceCurvatureScale (fun w=>a i • s.position w) p)
    {η:ℝ}(ηp:0<η) :
    let X:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
    let Y:=fun i (p:s.carrier)=>a i • s.position p
    ∃(σ L:ℝ)(ι:ℕ→ℕ)(q:ℕ→s.carrier)(ℓ:ℕ→ℝ)
      (G:∀k,OriginalAnchoredBlowupGraph (X (ι k)) (Y (ι k)) (q k) (ℓ k) L 24 σ 0)(M:ℕ→E3)(m:E3),
      0<σ ∧ σ≤η ∧ 0<L ∧ Tendsto ι atTop atTop ∧ (∀k,0<ℓ k) ∧ Tendsto ℓ atTop (𝓝 0) ∧
      Tendsto (fun k=>X (ι k) (q k)) atTop (𝓝 z) ∧ ‖m‖=1 ∧ Tendsto M atTop (𝓝 m) ∧
      ∀k,‖M k‖=1 ∧ ∀v:E3,inner ℝ v (M k)=(G k).T (surfaceCartesianEquiv v) 2:=by
  classical
  intro X Y
  let κ:=fun i=>surfaceCurvatureScale (Y i)
  obtain ⟨σ,L,C,sp,se,Lp,cp,⟨ν,normal⟩,gen⟩:=at_every_nonzero_raw_singularity_all_nearby_samples_reach_two_oppositely_oriented_macroscopic_original_sheets s ap shr z nz sing (n:=24) (by decide) η ηp
  let δ:=fun k:ℕ=>1/((k:ℝ)+1)
  have dpos(k:ℕ):0<δ k:=by dsimp only [δ];positivity
  have dzero:Tendsto δ atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  have pick(k:ℕ):∃i≥k,∃q:s.carrier,∃r:ℝ,
      Nonempty (OriginalAnchoredBlowupGraph (X i) (Y i) q r L 24 σ 0) ∧ 0<r ∧ r<δ k ∧ dist (X i q) z<2*δ k:=by
    obtain ⟨h,hp,select⟩:=gen ν normal (δ k) (dpos k) (C/δ k)
    have material:=sing (ball z (min h (δ k))) (ball_mem_nhds _ (lt_min hp (dpos k))) 0
    obtain ⟨i,ik,spoints,build⟩:=(eventually_ge_atTop k |>.and (material.and select)).exists
    obtain ⟨p,pz,_⟩:=spoints
    obtain ⟨q,path,big,kp,P,_,_⟩:=build p (ball_subset_ball (min_le_left _ _) pz)
    have cap:C/κ i q<δ k:=(div_lt_iff₀ kp).mpr (by have u: C<κ i q*δ k:=(div_lt_iff₀ (dpos k)).mp big;linarith only [u,mul_comm (κ i q) (δ k)])
    refine ⟨i,ik,q,C/κ i q,⟨P.first⟩,div_pos (zero_lt_one.trans_le cp) kp,cap,?_⟩
    linarith only [path.dist_le,(mem_ball.mp pz).trans_le (min_le_right h (δ k)),dist_triangle (X i q) (X i p) z]
  choose i large q r graphs pos cap near using pick
  let G:=fun k=>(graphs k).some
  have it:Tendsto i atTop atTop:=tendsto_atTop_mono large tendsto_id
  have rz:Tendsto r atTop (𝓝 0):=squeeze_zero (fun k=>(pos k).le) (fun k=>(cap k).le) dzero
  have qz:Tendsto (fun k=>X (i k) (q k)) atTop (𝓝 z):=by
    rw [Metric.tendsto_nhds]
    intro ε ep
    filter_upwards [dzero.eventually_lt_const (half_pos ep)] with k hk
    linarith only [near k,hk]
  let M:=fun k:ℕ=>coordinateToEuclidean ((G k).T.symm ![0,0,1])
  have phys(k:ℕ):‖M k‖=1 ∧ ∀v:E3,inner ℝ v (M k)=(G k).T (surfaceCartesianEquiv v) 2:=by
    obtain ⟨unit,_,_,vert,_⟩:=each_original_material_polar_frame_has_unit_physical_directions_and_exact_radial_reconstruction (G k).T (G k).graph.orthogonal 0
    exact ⟨unit,vert⟩
  obtain ⟨m,hm,f,inc,cv⟩:=(isCompact_sphere (0:E3) 1).tendsto_subseq (fun k=>show M k∈sphere 0 1 by rw [mem_sphere,dist_zero_right];exact (phys k).1)
  refine ⟨σ,L,i ∘ f,q ∘ f,r ∘ f,(fun k=>G (f k)),M ∘ f,m,sp,se,Lp,it.comp inc.tendsto_atTop,fun k=>pos _,rz.comp inc.tendsto_atTop,qz.comp inc.tendsto_atTop,?_,cv,fun k=>phys (f k)⟩
  simpa only [mem_sphere,dist_zero_right] using hm
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.any_nonzero_singularity_of_any_original_shrinking_sequence_has_macroscopic_anchored_graphs_with_a_common_limiting_normal
