import TwoAxisHelicoid.PaperTheWholeGeodesicPlaneIsAProperCoveringOfItsActualCenteredMinimalSupport
import TwoAxisHelicoid.PaperAllButFinitelyManyPhysicalRadiiInEachCompactWindowOfThePointedGeodesicPlaneHaveTrueLocalLevelCoordinates
import TwoAxisHelicoid.PaperTheProperGeodesicPlaneOfEveryPointedCurvatureBlowupIsLocallyBilipschitzWithUniformlyFiniteFibersOnEveryCompactSpatialWindow
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold Bundle
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian

/-- Blow up from any prescribed original samples tending to a nonzero genuine curvature
singularity. The whole pointed minimal support is the image of a single proper covering by
the plane. Its actual analytic charts and regular compact sections use the same blowup. -/
theorem every_original_material_sequence_approaching_a_nonzero_singularity_gives_a_pointed_minimal_support_properly_covered_by_the_entire_geodesic_plane_with_arbitrarily_large_regular_compact_physical_sections
    (s:PaperSurface){a:ℕ→ℝ}(ap:∀i,0<a i)(shr:Tendsto a atTop (𝓝 0))(z:E3)(nz:z≠0)
    (sing:∀V∈𝓝 z,∀H:ℝ,∀ᶠ i in atTop,∃w:s.carrier,a i • coordinateToEuclidean (s.position w)∈V ∧
      H<surfaceCurvatureScale (fun p=>a i • s.position p) w)
    (p:ℕ→s.carrier)(hit:Tendsto (fun i=>a i • coordinateToEuclidean (s.position (p i))) atTop (𝓝 z)):
    let X:=coordinateToEuclidean ∘ s.position
    ∃(ι:ℕ→ℕ)(q:ℕ→s.carrier)(b:ℕ→ℝ),Tendsto ι atTop atTop ∧
      Tendsto (fun j=>a (ι j) • X (q j)) atTop (𝓝 z) ∧
      (∀j,HasShortPhysicalPath (fun v=>a (ι j) • X v) (p (ι j)) (q j) (1/((j:ℝ)+1))) ∧
      Tendsto (fun j=>b j/a (ι j)) atTop atTop ∧
      let Y:=fun j (v:s.carrier)=>b j • (s.position v-s.position (q j))
      let Z:=fun j (v:s.carrier)=>b j • (X v-X (q j))
      (∀j,0<b j ∧ surfaceCurvatureScale (Y j) (q j)=1) ∧
      (∀R>0,∀ᶠ j in atTop,∀v:s.carrier,‖Z j v‖<R → surfaceCurvatureScale (Y j) v≤2) ∧
      ∀l:Ultrafilter ℕ,(l:Filter ℕ)≤atTop→∃F:ℂ→E3,Nonempty (CenteredOriginalPlaneCharts s q b l F) ∧ IsProperMap F ∧
        range F=materialSetTrace l (fun j=>range (Z j)) ∧ F 0=0 ∧
        TendstoLocallyUniformly (fun j=>s.pointedPhysicalExponential (q j) (b j)) F (l:Filter ℕ) ∧
        (let f:=fun u=>(⟨F u,mem_range_self u⟩:range F)
         IsProperMap f ∧ IsLocalHomeomorph f ∧ IsCoveringMap f ∧ ∀y:range F,(f ⁻¹' {y}).Finite) ∧
        (∀r₁ r₂:ℝ,r₁<r₂→∃r∈Ioo r₁ r₂,IsCompact (F ⁻¹' sphere (0:E3) r) ∧
          ∀u:ℂ,‖F u‖=r→∃e:OpenPartialHomeomorph ℂ ℂ,u∈e.source ∧ ∀v∈e.source,(e v).re=‖F v‖^2) ∧
        ∀m:E3,‖m‖=1→∀r>0,∃v:ℂ,‖F v‖<r ∧ 0 < inner ℝ (F v) m:=by
  intro X
  obtain ⟨ι,q,b,it,qz,short,cg,unit,cur,all⟩:=the_entire_pointed_spatial_trace_at_every_original_nonzero_singularity_is_a_proper_locally_bilipschitz_geodesic_plane_of_uniformly_finite_local_multiplicity s ap shr z nz sing p hit
  have sing'(V:Set E3)(nv:V∈𝓝 z)(H:ℝ):∀ᶠ j in atTop,∃w:s.carrier,a (ι j) • X w∈V ∧ H<surfaceCurvatureScale (fun p=>a (ι j) • s.position p) w:=it.eventually (sing V nv H)
  have bp(j:ℕ):0<b j:=(unit j).1
  have normal:=(curvature_control_in_a_unit_pointed_window_at_a_nonzero_original_singularity_forces_scale_separation_and_exhaustion_by_normal_balls s (a:=a ∘ ι) (fun j=>ap _) (shr.comp it) z nz sing' q qz b bp (cur 1 zero_lt_one)).2
  refine ⟨ι,q,b,it,qz,short,cg,?_⟩
  intro Y Z
  refine ⟨unit,cur,?_⟩
  intro l finer
  obtain ⟨F,pr,support,zero,limit,_,_,side⟩:=all l finer
  obtain ⟨A⟩:=true_pointed_minimal_charts_cover_the_geodesic_plane_limit_of_any_spatially_curvature_controlled_sequence_with_exhausting_normal_balls s l q b bp F pr.continuous limit (fun R rp=>(normal R rp).filter_mono finer) (fun R rp=>(cur R rp).filter_mono finer)
  exact ⟨F,⟨A⟩,pr,support,zero,limit,A.proper_covering_of_whole_range bp pr,fun _ _ sub=>A.every_positive_radius_interval_has_a_regular_compact_physical_section pr sub,side⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_original_material_sequence_approaching_a_nonzero_singularity_gives_a_pointed_minimal_support_properly_covered_by_the_entire_geodesic_plane_with_arbitrarily_large_regular_compact_physical_sections
