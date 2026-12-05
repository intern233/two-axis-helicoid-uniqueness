import TwoAxisHelicoid.PaperEveryIsolatedCoreBlowdownOfAnUnmarkedOriginalSurfaceRealizesAllConjugateDifferencesAtEveryPrescribedPairOnItsCentralPlane
import TwoAxisHelicoid.PaperClosedDirectionsQuadraticCurvatureDichotomy
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace Matrix
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- At each sufficiently large physical radius, one plane works
simultaneously for every ordered pair in its normalized disk and every
signed companion difference in the prescribed bounded interval. -/
theorem under_quadratic_curvature_decay_every_sufficiently_large_original_radius_realizes_every_bounded_signed_companion_difference_uniformly_over_every_pair_of_points_of_one_central_disk
    (s:PaperSurface){C R₀:ℝ}(positive:0<C)
    (cap:∀q:s.carrier,R₀≤‖coordinateToEuclidean (s.position q)‖ →
      ‖coordinateToEuclidean (s.position q)‖*surfaceCurvatureScale s.position q≤C)
    (K:Set s.carrier) (Y R:s.carrier→RawSpatialCoordinates) (ck:IsCompact K)
    (rc:Continuous (coordinateToEuclidean ∘ R)) (ru:∀ q,‖coordinateToEuclidean (R q)‖=1)
    (ro:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (coordinateToEuclidean (R q))=0)
    (companion:∀(p:ℂ→s.carrier)(u:ℂ),p u∉K→DifferentiableAt ℝ (s.position ∘ p) u→
      DifferentiableAt ℝ (Y ∘ p) u ∧ ∀v:ℂ,fderiv ℝ (Y ∘ p) u v= -(R (p u) ⨯₃ fderiv ℝ (s.position ∘ p) u v) ∧
        ‖coordinateToEuclidean (fderiv ℝ (Y ∘ p) u v)‖=‖coordinateToEuclidean (fderiv ℝ (s.position ∘ p) u v)‖)
    (D H ε:ℝ)(ep:0<ε):
    let X:=coordinateToEuclidean ∘ s.position
    let V:=coordinateToEuclidean ∘ Y
    ∀ᶠ r:ℝ in atTop,∃n:E3,‖n‖=1 ∧ ∀x∈closedBall (0:E3) D,inner ℝ x n=0 →
      ∀z∈closedBall (0:E3) D,inner ℝ z n=0 → ∀t∈Icc (-H) H,∃p q:s.carrier,
        dist (r⁻¹ • X p) x<ε ∧ dist (r⁻¹ • X q) z<ε ∧
        dist (inner ℝ (r⁻¹ • V p-r⁻¹ • V q) n) t<ε:=by
  classical
  intro X V
  let G (r:ℝ)(n x z:E3)(t:ℝ):Prop:=∃p q:s.carrier,dist (r⁻¹ • X p) x<ε ∧
    dist (r⁻¹ • X q) z<ε ∧ dist (inner ℝ (r⁻¹ • V p-r⁻¹ • V q) n) t<ε
  let Q (r:ℝ):Prop:=∃n:E3,‖n‖=1 ∧ ∀x∈closedBall (0:E3) D,inner ℝ x n=0 →
    ∀z∈closedBall (0:E3) D,inner ℝ z n=0 → ∀t∈Icc (-H) H,G r n x z t
  change ∀ᶠ r in atTop,Q r
  rw [eventually_atTop]
  by_contra fail
  push Not at fail
  choose r lower miss using (fun i:ℕ=>fail ((i:ℝ)+1))
  let a:=fun i=>(r i)⁻¹
  have rp(i:ℕ):0<r i:=lt_of_lt_of_le (by positivity) (lower i)
  have pos(i:ℕ):0<a i:=inv_pos.mpr (rp i)
  have shrink:Tendsto a atTop (𝓝 0):=by
    refine squeeze_zero (fun i=>(pos i).le) (fun i=>?_) tendsto_one_div_add_atTop_nhds_zero_nat
    rw [one_div]
    exact inv_anti₀ (by positivity) (lower i)
  obtain ⟨φ,S,L,l,mono,_,_,_,_,fine,bl,rg,ht,off,⟨A⟩,_⟩:=paper_raw_blowdown_regular_atlas s a pos shrink
  have sh:=shrink.comp mono.tendsto_atTop
  obtain ⟨m,cent,_⟩:=every_actual_blowdown_of_an_unmarked_original_surface_has_a_central_plane_and_a_closed_parallel_flat_height_set s fine sh A bl rg ht off
  have core:=quadratic_decay_implies_blowdown_S_subset_origin s positive cap A.positive sh bl
  obtain ⟨n,fc,pairs⟩:=every_isolated_core_blowdown_of_an_unmarked_original_surface_has_all_prescribed_actual_companion_differences_at_every_pair_of_points_of_its_central_plane s fine sh A bl rg ht off (fun z hz=>core hz) cent K Y R ck rc ru ro companion
  have bad(i:ℕ):¬(∀x∈closedBall (0:E3) D,inner ℝ x n=0 → ∀z∈closedBall (0:E3) D,inner ℝ z n=0 →
      ∀t∈Icc (-H) H,G (r (φ i)) n x z t):=fun good=>miss (φ i) ⟨n,fc.1,good⟩
  push Not at bad
  choose u uB uN v vB vN w wB wrong using bad
  obtain ⟨x,_,limx⟩:=(isCompact_closedBall (0:E3) D).ultrafilter_le_nhds' (l.map u) (show ∀ᶠ i in (l:Filter ℕ),u i∈closedBall 0 D from .of_forall uB)
  obtain ⟨z,_,limz⟩:=(isCompact_closedBall (0:E3) D).ultrafilter_le_nhds' (l.map v) (show ∀ᶠ i in (l:Filter ℕ),v i∈closedBall 0 D from .of_forall vB)
  obtain ⟨t,_,limt⟩:=isCompact_Icc.ultrafilter_le_nhds' (l.map w) (show ∀ᶠ i in (l:Filter ℕ),w i∈Icc (-H) H from .of_forall wB)
  have ux:Tendsto u (l:Filter ℕ) (𝓝 x):=limx
  have vz:Tendsto v (l:Filter ℕ) (𝓝 z):=limz
  have wt:Tendsto w (l:Filter ℕ) (𝓝 t):=limt
  have xn:inner ℝ x n=0:=tendsto_nhds_unique (ux.inner (tendsto_const_nhds (x:=n))) (tendsto_const_nhds.congr (fun i=>(uN i).symm))
  have zn:inner ℝ z n=0:=tendsto_nhds_unique (vz.inner (tendsto_const_nhds (x:=n))) (tendsto_const_nhds.congr (fun i=>(vN i).symm))
  obtain ⟨p,q,lx,lz,lt⟩:=pairs x xn z zn t
  have first:∀ᶠ i in (l:Filter ℕ),dist ((r (φ i))⁻¹ • X (p i)) (u i)<ε:=by
    apply (lx.dist ux).eventually_lt_const
    simpa only [dist_self] using ep
  have second:∀ᶠ i in (l:Filter ℕ),dist ((r (φ i))⁻¹ • X (q i)) (v i)<ε:=by
    apply (lz.dist vz).eventually_lt_const
    simpa only [dist_self] using ep
  have third:∀ᶠ i in (l:Filter ℕ),dist (inner ℝ ((r (φ i))⁻¹ • V (p i)-(r (φ i))⁻¹ • V (q i)) n) (w i)<ε:=by
    apply (lt.dist wt).eventually_lt_const
    simpa only [dist_self] using ep
  obtain ⟨i,hi,hj,hk⟩:=(first.and (second.and third)).exists
  exact wrong i ⟨p i,q i,hi,hj,hk⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.under_quadratic_curvature_decay_every_sufficiently_large_original_radius_realizes_every_bounded_signed_companion_difference_uniformly_over_every_pair_of_points_of_one_central_disk
