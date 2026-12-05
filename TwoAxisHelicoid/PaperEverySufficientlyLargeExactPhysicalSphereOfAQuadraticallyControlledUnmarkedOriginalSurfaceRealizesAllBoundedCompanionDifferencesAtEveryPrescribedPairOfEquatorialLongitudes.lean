import TwoAxisHelicoid.PaperEveryIsolatedCoreBlowdownOfAnUnmarkedOriginalSurfaceRealizesAllConjugateDifferencesAtEveryPrescribedPairOnItsCentralPlane
import TwoAxisHelicoid.PaperNearEveryRegularPointOfATrueCentralEquatorOneCanMoveEachOriginalSampleToTheExactSphereAndPrescribedLongitudeWithArbitrarilySmallCompanionChange
import TwoAxisHelicoid.PaperClosedDirectionsQuadraticCurvatureDichotomy
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace Matrix
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- On every sufficiently large exact physical sphere there is one
equator such that all bounded signed conjugate differences occur
to the prescribed accuracy for any two prescribed longitudes. Both
points lie on the sphere and retain their exact longitudes. -/
theorem on_each_sufficiently_large_exact_physical_sphere_of_a_quadratically_controlled_unmarked_original_surface_all_bounded_companion_differences_are_approximated_at_every_ordered_pair_of_exact_equatorial_longitudes
    (s:PaperSurface){C R₀:ℝ}(positive:0<C)
    (cap:∀q:s.carrier,R₀≤‖coordinateToEuclidean (s.position q)‖ →
      ‖coordinateToEuclidean (s.position q)‖*surfaceCurvatureScale s.position q≤C)
    (K:Set s.carrier) (Y R:s.carrier→RawSpatialCoordinates) (ck:IsCompact K)
    (rc:Continuous (coordinateToEuclidean ∘ R)) (ru:∀ q,‖coordinateToEuclidean (R q)‖=1)
    (ro:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (coordinateToEuclidean (R q))=0)
    (companion:∀(p:ℂ→s.carrier)(u:ℂ),p u∉K→DifferentiableAt ℝ (s.position ∘ p) u→
      DifferentiableAt ℝ (Y ∘ p) u ∧ ∀v:ℂ,fderiv ℝ (Y ∘ p) u v= -(R (p u) ⨯₃ fderiv ℝ (s.position ∘ p) u v) ∧
        ‖coordinateToEuclidean (fderiv ℝ (Y ∘ p) u v)‖=‖coordinateToEuclidean (fderiv ℝ (s.position ∘ p) u v)‖)
    (H ε:ℝ)(ep:0<ε):
    let X:=coordinateToEuclidean ∘ s.position
    let V:=coordinateToEuclidean ∘ Y
    ∀ᶠ r:ℝ in atTop,∃n:E3,‖n‖=1 ∧ ∀x∈sphere (0:E3) 1, inner ℝ x n=0 →
      ∀z∈sphere (0:E3) 1, inner ℝ z n=0 → ∀t∈Icc (-H) H,∃p q:s.carrier,∃U b W c:ℝ,
        ‖X p‖=r ∧ ‖X q‖=r ∧ 0<U ∧ 0<W ∧ |U-1|<ε ∧ |W-1|<ε ∧
        r⁻¹ • X p=U • x+b • n ∧ r⁻¹ • X q=W • z+c • n ∧ |b|<ε ∧ |c|<ε ∧
        dist (inner ℝ (r⁻¹ • V p-r⁻¹ • V q) n) t<ε:=by
  classical
  intro X V
  let G (r:ℝ)(n x z:E3)(t:ℝ):Prop:=∃p q:s.carrier,∃U b W c:ℝ,‖X p‖=r ∧ ‖X q‖=r ∧ 0<U ∧ 0<W ∧ |U-1|<ε ∧ |W-1|<ε ∧ r⁻¹ • X p=U • x+b • n ∧
    r⁻¹ • X q=W • z+c • n ∧ |b|<ε ∧ |c|<ε ∧ dist (inner ℝ (r⁻¹ • V p-r⁻¹ • V q) n) t<ε
  let Q (r:ℝ):Prop:=∃n:E3,‖n‖=1 ∧ ∀x∈sphere (0:E3) 1, inner ℝ x n=0 →
    ∀z∈sphere (0:E3) 1, inner ℝ z n=0 → ∀t∈Icc (-H) H,G r n x z t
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
  have bad(i:ℕ):¬(∀x∈sphere (0:E3) 1, inner ℝ x n=0 → ∀z∈sphere (0:E3) 1, inner ℝ z n=0 →
      ∀t∈Icc (-H) H,G (r (φ i)) n x z t):=fun good=>miss (φ i) ⟨n,fc.1,good⟩
  push Not at bad
  choose u uB uN v vB vN w wB wrong using bad
  obtain ⟨x,xu',limx⟩:=(isCompact_sphere (0:E3) 1).ultrafilter_le_nhds' (l.map u) (show ∀ᶠ i in (l:Filter ℕ),u i∈sphere 0 1 from .of_forall uB)
  obtain ⟨z,zu',limz⟩:=(isCompact_sphere (0:E3) 1).ultrafilter_le_nhds' (l.map v) (show ∀ᶠ i in (l:Filter ℕ),v i∈sphere 0 1 from .of_forall vB)
  obtain ⟨t,_,limt⟩:=isCompact_Icc.ultrafilter_le_nhds' (l.map w) (show ∀ᶠ i in (l:Filter ℕ),w i∈Icc (-H) H from .of_forall wB)
  have ux:Tendsto u (l:Filter ℕ) (𝓝 x):=limx
  have vz:Tendsto v (l:Filter ℕ) (𝓝 z):=limz
  have wt:Tendsto w (l:Filter ℕ) (𝓝 t):=limt
  have xn:inner ℝ x n=0:=tendsto_nhds_unique (ux.inner (tendsto_const_nhds (x:=n))) (tendsto_const_nhds.congr (fun i=>(uN i).symm))
  have zn:inner ℝ z n=0:=tendsto_nhds_unique (vz.inner (tendsto_const_nhds (x:=n))) (tendsto_const_nhds.congr (fun i=>(vN i).symm))
  obtain ⟨p,q,lx,lz,lt⟩:=pairs x xn z zn t
  have xu:‖x‖=1:=mem_sphere_zero_iff_norm.mp xu'
  have zu:‖z‖=1:=mem_sphere_zero_iff_norm.mp zu'
  have nx:x≠0:=by intro h;rw [h,norm_zero] at xu;norm_num at xu
  have nz:z≠0:=by intro h;rw [h,norm_zero] at zu;norm_num at zu
  have e:0<ε/4:=by positivity
  obtain ⟨δ,δp,ar⟩:=near_every_regular_point_of_the_central_equator_each_original_sample_can_be_moved_onto_the_exact_sphere_at_each_prescribed_nearby_longitude_with_arbitrarily_small_companion_change s fine sh A rg ht off fc (fun xx=>nx (core xx)) xu xn K Y R ck companion (ε/4) e
  obtain ⟨η,ηp,br⟩:=near_every_regular_point_of_the_central_equator_each_original_sample_can_be_moved_onto_the_exact_sphere_at_each_prescribed_nearby_longitude_with_arbitrarily_small_companion_change s fine sh A rg ht off fc (fun zz=>nz (core zz)) zu zn K Y R ck companion (ε/4) e
  have first:∀ᶠ i in (l:Filter ℕ),dist ((r (φ i))⁻¹ • X (p i)) (u i)<δ:=by
    apply (lx.dist ux).eventually_lt_const
    simpa only [dist_self] using δp
  have second:∀ᶠ i in (l:Filter ℕ),dist ((r (φ i))⁻¹ • X (q i)) (v i)<η:=by
    apply (lz.dist vz).eventually_lt_const
    simpa only [dist_self] using ηp
  have init:∀ᶠ i in (l:Filter ℕ),dist (inner ℝ ((r (φ i))⁻¹ • V (p i)-(r (φ i))⁻¹ • V (q i)) n) (w i)<ε/4:=by
    apply (lt.dist wt).eventually_lt_const
    simpa only [dist_self] using e
  have valid:∀ᶠ i in (l:Filter ℕ),G (r (φ i)) n (u i) (v i) (w i):=by
    filter_upwards [ar,br,Metric.tendsto_nhds.mp ux δ δp,Metric.tendsto_nhds.mp vz η ηp,first,second,init] with i α β uc vc pc qc gap
    obtain ⟨P,U,b,up,unear,bsmall,ix,pSphere,closeP⟩:=α (u i) (mem_sphere_zero_iff_norm.mp (uB i)) (uN i) (p i) uc pc
    obtain ⟨Q,V₀,c,vp,vnear,csmall,iz,qSphere,closeQ⟩:=β (v i) (mem_sphere_zero_iff_norm.mp (vB i)) (vN i) (q i) vc qc
    let W:=fun z:s.carrier=>(r (φ i))⁻¹ • V z
    have ax:|inner ℝ (W P-W (p i)) n|<ε/4:=by
      apply lt_of_le_of_lt (abs_real_inner_le_norm _ _)
      rw [fc.1,mul_one,←dist_eq_norm]
      exact closeP
    have az:|inner ℝ (W Q-W (q i)) n|<ε/4:=by
      apply lt_of_le_of_lt (abs_real_inner_le_norm _ _)
      rw [fc.1,mul_one,←dist_eq_norm]
      exact closeQ
    have physical(q₀:s.carrier)(h:‖(r (φ i))⁻¹ • X q₀‖=1):‖X q₀‖=r (φ i):=by
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (rp _).le)] at h
      calc
        ‖X q₀‖=r (φ i)*((r (φ i))⁻¹*‖X q₀‖):=by rw [←mul_assoc,mul_inv_cancel₀ (rp _).ne',one_mul]
        _=r (φ i):=by rw [h,mul_one]
    refine ⟨P,Q,U,b,V₀,c,physical P pSphere,physical Q qSphere,up,vp,unear.trans (by linarith),vnear.trans (by linarith),ix,iz,bsmall.trans (by linarith),csmall.trans (by linarith),?_⟩
    change dist (inner ℝ (W P-W Q) n) (w i)<ε
    change dist (inner ℝ (W (p i)-W (q i)) n) (w i)<ε/4 at gap
    rw [Real.dist_eq,inner_sub_left] at gap ⊢
    rw [inner_sub_left] at ax az
    rcases abs_lt.mp ax with ⟨a₁,a₂⟩
    rcases abs_lt.mp az with ⟨b₁,b₂⟩
    rcases abs_lt.mp gap with ⟨g₁,g₂⟩
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  obtain ⟨i,hi⟩:=valid.exists
  exact wrong i hi
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.on_each_sufficiently_large_exact_physical_sphere_of_a_quadratically_controlled_unmarked_original_surface_all_bounded_companion_differences_are_approximated_at_every_ordered_pair_of_exact_equatorial_longitudes
