import TwoAxisHelicoid.PaperRegularSquaredSpatialRadiusCoordinatesOfTheActualPointedPlaneGiveAProperlyEmbeddedWholePlane
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold Bundle
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian

/-- From any original sequence at a nonzero true curvature singularity, the same
point selections, scales and ultrafilter limit produce a properly embedded topological
plane with actual harmonic minimal charts. Its image exhausts the entire spatial
material trace, and crosses each plane through the curvature-normalized origin. -/
theorem every_original_material_sequence_at_a_nonzero_genuine_singularity_produces_a_properly_embedded_entire_nonflat_pointed_minimal_plane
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
      ∀l:Ultrafilter ℕ,(l:Filter ℕ)≤atTop→∃F:ℂ→E3,Nonempty (CenteredOriginalPlaneCharts s q b l F) ∧ IsProperMap F ∧ Topology.IsClosedEmbedding F ∧
        range F=materialSetTrace l (fun j=>range (Z j)) ∧ F 0=0 ∧
        TendstoLocallyUniformly (fun j=>s.pointedPhysicalExponential (q j) (b j)) F (l:Filter ℕ) ∧
        (let f:=fun u=>(⟨F u,mem_range_self u⟩:range F)
         IsProperMap f ∧ IsLocalHomeomorph f ∧ IsCoveringMap f ∧ ∀y:range F,(f ⁻¹' {y}).Finite) ∧
        (∀r₁ r₂:ℝ,r₁<r₂→∃r∈Ioo r₁ r₂,IsCompact (F ⁻¹' sphere (0:E3) r) ∧
          ∀u:ℂ,‖F u‖=r→∃e:OpenPartialHomeomorph ℂ ℂ,u∈e.source ∧ ∀v∈e.source,(e v).re=‖F v‖^2) ∧
        ∀m:E3,‖m‖=1→∀r>0,∃v:ℂ,‖F v‖<r ∧ 0 < inner ℝ (F v) m:=by
  intro X
  obtain ⟨ι,q,b,it,qz,short,grow,unit,cur,all⟩:=every_original_material_sequence_approaching_a_nonzero_singularity_gives_a_pointed_minimal_support_properly_covered_by_the_entire_geodesic_plane_with_arbitrarily_large_regular_compact_physical_sections s ap shr z nz sing p hit
  refine ⟨ι,q,b,it,qz,short,grow,?_⟩
  intro Y Z
  refine ⟨unit,cur,?_⟩
  intro l finer
  obtain ⟨F,⟨A⟩,proper,support,zero,limit,cover,sections,side⟩:=all l finer
  exact ⟨F,⟨A⟩,proper,A.closed_embedding_of_entire_geodesic_plane (fun j=>(unit j).1) proper,support,zero,limit,cover,sections,side⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_original_material_sequence_at_a_nonzero_genuine_singularity_produces_a_properly_embedded_entire_nonflat_pointed_minimal_plane
