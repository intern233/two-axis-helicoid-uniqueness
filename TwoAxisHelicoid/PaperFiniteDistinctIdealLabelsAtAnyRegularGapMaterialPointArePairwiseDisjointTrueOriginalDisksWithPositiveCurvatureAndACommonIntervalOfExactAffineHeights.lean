import TwoAxisHelicoid.PaperEveryBallOfEveryShrinkingSecondaryZoomAtANonzeroPrimaryPositionHasOnlyTrueOriginalOpenDiskComponentsRegardlessOfItsSecondaryCurvatureSingularities
import TwoAxisHelicoid.PaperInEveryRegularHeightGapEveryPrescribedIdealLabelOfAPointIsRealizedWithPersistentlyPositiveTrueCurvatureOnItsOwnOriginalMaterialComponentInEveryNeighborhood
import TwoAxisHelicoid.PaperThroughEveryOriginalIdealMarkAtARegularGapMaterialPointOneWholeIntervalOfExactAffineHeightsIsRealizedOnTheSameLabeledComponentsInEveryNeighborhood
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold
/-- At one regular material point, any finite family of distinct actual limiting marks is represented by disjoint original disk components of the very same spatial ball, each carrying persistent positive curvature and realizing the same open interval of exact affine heights. -/
theorem FirstMergerRawBlowdown.distinct_ideal_limits_at_one_regular_gap_point_give_disjoint_original_material_disks_with_uniform_curvature_and_exact_height_intervals
    {s:PaperSurface}{o:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s o a)
    {N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){S:ChartedSpace ℂ s.image}(hS:IsComplexStructureOf s.image N S)
    (j:s.carrier≃ₜs.image)(jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    (d:OpenPartialHomeomorph s.image ℂ){r₀ R₀:ℝ}(rpos:0<r₀)
    (ad:letI:=S;d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω s.image)
    (target:d.target={z:ℂ|r₀<‖z‖ ∧ ‖z‖<R₀})
    (core:IsCompact d.sourceᶜ)(lim:Tendsto (fun p:s.image=>‖d p‖) (cocompact s.image) (𝓝 r₀))
    {m w:E3}(flat:IsFlatBlowdownPlane D.atlas m 0)(nz:w≠0)(level:inner ℝ w m=0)
    (p:ℕ→s.carrier){t:ℕ→ℝ}(tp:∀i,0<t i)(tz:Tendsto t (D.l:Filter ℕ) (𝓝 0)):
    let c:=fun i=>a i • coordinateToEuclidean (s.position (p i))
    let b:=fun i=>a i/t i
    let Z:=fun i u=>coordinateToEuclidean (centeredCurvatureDilation s.position (p i) (b i) u)
    let S:=ActualSecondaryCurvatureConcentrations s a t c (D.l:Filter ℕ)
    let H:=fun x:E3=>inner ℝ m x
    Tendsto c (D.l:Filter ℕ) (𝓝 w) → Tendsto (fun i=>t i*surfaceCurvatureScale (fun u=>a i • s.position u) (p i)) (D.l:Filter ℕ) atTop →
    ∀{x:E3},H x∉H '' S → ∀{k:ℕ}(v:Fin k→ℂ)(q:Fin k→ℕ→s.carrier),Injective v →
    (∀g,Tendsto (fun i=>Z i (q g i)) (D.l:Filter ℕ) (𝓝 x)) →
    (∀g,Tendsto (fun i=>d (j (q g i))) (D.l:Filter ℕ) (𝓝 (v g))) →
    ∀{n:E3},‖n‖=1 → ∀{U:Set E3},U∈𝓝 x → ∃ρ>0,ball x ρ⊆U ∧ ∃ε>0,∃δ>0,
      ∀V:Fin k→Set ℂ,(∀g,V g∈𝓝 (v g)) → ∀ᶠ i in (D.l:Filter ℕ),
        let C:=fun g=>connectedComponentIn ((Z i) ⁻¹' ball x ρ) (q g i)
        Pairwise (fun g h=>Disjoint (C g) (C h)) ∧ ∀g,Nonempty (C g ≃ₜ complexUnitDisk) ∧
          (∃z∈C g,ε≤t i*surfaceCurvatureScale (fun u=>a i • s.position u) z ∧ j z∈d.source ∧ d (j z)∈V g) ∧
          ∀h∈ball (inner ℝ n x) δ,∃z∈C g,inner ℝ n (Z i z)=h ∧ j z∈d.source ∧ d (j z)∈V g:=by
  classical
  intro c b Z S H here large x gap k v q vin hit label n unit U Ux
  let Y:=fun i (u:s.carrier)=>(t i)⁻¹ • (a i • coordinateToEuclidean (s.position u)-c i)
  have eq(i:ℕ):Y i=Z i:=by
    funext u; dsimp only [Z,Y,b,c,centeredCurvatureDilation]
    rw [map_smul,map_sub,←smul_sub,smul_smul,div_eq_inv_mul]
  have free:x∉S:=fun bad=>gap ⟨x,bad,rfl⟩
  obtain ⟨D₀,dp,small⟩:=all_regular_secondary_ball_components_at_an_off_origin_primary_core_retain_their_original_ideal_angle s rfl j jp normal hS d ad core rpos target lim D.l a t c D.marks.positive tp (D.marks.shrinks.mono_left D.finer) tz nz here free
  obtain ⟨R,Rp,RU⟩:=Metric.mem_nhds_iff.mp Ux
  let ρ:=min D₀ (R/4)
  have ρp:0<ρ:=lt_min dp (by positivity)
  have cap:2*ρ≤R:=by linarith only [show ρ≤R/4 from min_le_right _ _,Rp]
  let B:=ball x (2*ρ)
  have Bx:B∈𝓝 x:=ball_mem_nhds x (by positivity)
  have positive(g h:Fin k):∀ᶠ d₀:ℝ in 𝓝[>] 0,g≠h→4*d₀<dist (v g) (v h):=by
    by_cases e:g=h
    · exact Eventually.of_forall fun _ hh=>(hh e).elim
    have z:0<dist (v g) (v h):=dist_pos.mpr (fun he=>e (vin he))
    exact (show ∀ᶠ d₀:ℝ in 𝓝[>] 0,d₀<dist (v g) (v h)/4 from nhdsWithin_le_nhds (Iio_mem_nhds (by linarith))).mono fun _ hh _=>by linarith
  obtain ⟨d₀,d₀p,apart⟩:=((show ∀ᶠ d₀:ℝ in 𝓝[>] 0,0<d₀ from self_mem_nhdsWithin).and
    (Filter.eventually_all.mpr fun g=>Filter.eventually_all.mpr fun h=>positive g h)).exists
  choose A ha ab ε ep pos using fun g=>D.every_original_ideal_label_at_a_regular_gap_material_point_is_realized_on_its_very_own_ball_component_with_uniformly_positive_secondary_curvature_in_every_neighborhood normal hS j jp d rpos ad target core lim flat nz level p (q g) tp tz here large gap (hit g) (label g) Bx
  choose F hf fb δ dp' fill using fun g=>D.each_original_ideal_label_at_a_regular_gap_material_point_extends_through_a_whole_interval_of_exact_affine_heights_on_its_own_component_in_each_small_spatial_neighborhood normal hS j jp d rpos ad target core lim flat nz level p (q g) tp tz here large gap (hit g) (label g) unit Bx
  have tiny(f:Fin k→ℝ)(fp:∀g,0<f g):∃e>0,∀g,e<f g:=
    ((show ∀ᶠ e:ℝ in 𝓝[>] 0,0<e from self_mem_nhdsWithin).and (Filter.eventually_all.mpr fun g=>nhdsWithin_le_nhds (Iio_mem_nhds (fp g)))).exists
  obtain ⟨e,ep',emin⟩:=tiny ε ep
  obtain ⟨d₁,d₁p,dmin⟩:=tiny δ dp'
  have disks:=all_ball_components_on_any_shrinking_secondary_zoom_at_a_nonzero_primary_position_are_actual_open_disks s D.marks.positive tp (D.marks.shrinks.mono_left D.finer) tz nz here x (2*ρ)
  refine ⟨2*ρ,by positivity,(ball_subset_ball cap).trans RU,e,ep',d₁,d₁p,?_⟩
  intro V openV
  filter_upwards [small ρ ρp (min_le_left _ _) d₀ d₀p,disks,
    Filter.eventually_all.mpr fun g=>Metric.tendsto_nhds.mp (hit g) ρ ρp,
    Filter.eventually_all.mpr fun g=>Metric.tendsto_nhds.mp (label g) d₀ d₀p,
    Filter.eventually_all.mpr fun g=>pos g (V g) (openV g),
    Filter.eventually_all.mpr fun g=>fill g (V g) (openV g)] with i osc disk center mark cur heights
  have near(g:Fin k):dist (Y i (q g i)) x<ρ:=by rw [eq];exact center g
  have inB(g:Fin k):Y i (q g i)∈B:=mem_ball.mpr (by linarith only [near g,ρp])
  constructor
  · intro g h gh
    apply Set.disjoint_left.mpr
    intro u hu hv
    have same:connectedComponentIn ((Z i) ⁻¹' B) (q g i)=connectedComponentIn ((Z i) ⁻¹' B) (q h i):=(connectedComponentIn_eq hu).trans (connectedComponentIn_eq hv).symm
    have belongs:q h i∈connectedComponentIn ((Y i) ⁻¹' B) (q g i):=by
      rw [eq,same];apply mem_connectedComponentIn
      change Z i (q h i)∈B
      rw [←eq i];exact inB h
    have z:dist (d (j (q h i))) (d (j (q g i)))<d₀:=(osc _ (near g) _ belongs).2
    have t₁:=dist_triangle (v h) (d (j (q h i))) (v g)
    have t₂:=dist_triangle (d (j (q h i))) (d (j (q g i))) (v g)
    rw [dist_comm (v h) (d (j (q h i)))] at t₁
    linarith only [t₁,t₂,mark g,mark h,z,apart h g gh.symm,d₀p]
  · intro g
    refine ⟨?_,?_,?_⟩
    · rw [←eq i]
      exact disk (q g i) (inB g)
    · obtain ⟨z,hitZ,high,src,vz⟩:=cur g
      exact ⟨z,connectedComponentIn_mono _ (preimage_mono (ab g)) hitZ,(emin g).le.trans high,src,vz⟩
    · intro h hh
      obtain ⟨z,hitZ,hz,src,vz⟩:=heights g h (ball_subset_ball (dmin g).le hh)
      exact ⟨z,connectedComponentIn_mono _ (preimage_mono (fb g)) hitZ,hz,src,vz⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.FirstMergerRawBlowdown.distinct_ideal_limits_at_one_regular_gap_point_give_disjoint_original_material_disks_with_uniform_curvature_and_exact_height_intervals
