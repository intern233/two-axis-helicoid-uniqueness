import TwoAxisHelicoid.PaperEveryGenuineMaterialCenteredSecondaryZoomCarriesARegularMinimalLeafAtlasOnItsActualSpaceTraceOffExactlyItsTrueCurvatureConcentrations
import TwoAxisHelicoid.PaperTheEntireSpatialImageOfEachGenuineNegativeSecondaryCanonicalCoverIsLocallyOneTruePhysicalDiskAtEveryPointAndItsSignedOriginalNormalVariesContinuously
import TwoAxisHelicoid.PaperEveryActualSecondaryLeafInAnOpenRegionWhereEachPointHasJustOnePhysicalDiskGermIsAnIntrinsicProperEmbeddingIntoThatRegionAndItsSpatialImageIsRelativelyClosed
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold Complex InnerProductSpace MeasureTheory
open scoped Topology RealInnerProductSpace ContDiff ENNReal
theorem RegularCenteredMaterialTrack.the_whole_negative_test_image_is_spatially_open_inside_the_full_original_material_trace
    {s:PaperSurface}{q:ℕ→s.carrier}{b:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(bp:∀i,0<b i)
    {ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν){F:ℂ→Fin 3→ℝ}{Ω:Set ℂ}(domain:Ω=univ ∨ Ω=ball (0:ℂ) 1)
    (track:RegularCenteredMaterialTrack q b l (coordinateToEuclidean ∘ F) Ω)
    (geom:∀z∈Ω,(∀j,HarmonicAt (fun w=>F w j) z) ∧ ConformalCoordinateDerivatives F z ∧ Injective (fderiv ℝ F z))
    (trial:∃φ:ℂ→ℝ,ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ⊆Ω ∧
      (∫z,planeGradientSq φ z-jacobiPotentialDensity F z*(φ z)^2)<0):
    let Z:=fun i v=>coordinateToEuclidean (centeredCurvatureDilation s.position (q i) (b i) v)
    let X:=coordinateToEuclidean ∘ F
    let U:=X '' Ω
    let L:=materialSetTrace l (fun i=>range (Z i))
    ∀x∈U,U∈𝓝[L] x := by
  intro Z X U L x hx
  obtain ⟨z,iz,atZ⟩:=hx
  obtain ⟨Q,u,iu,ee,_⟩:=track.germ z iz
  have eq:coordinateToEuclidean (Q.position u)=x:=ee.trans atZ
  have no:coordinateToEuclidean (F z)∉areaConcentrationSet (fun i V=>(ENNReal.ofReal (b i))^2*s.physicalRiemannianArea ((Z i) ⁻¹' V)) (l:Filter ℕ):=by
    intro bad
    obtain ⟨φ,sf,cp,ip,neg⟩:=trial
    exact neg.not_ge ((track.true_area_concentration_at_any_mark_of_a_canonical_harmonic_cover_gives_full_jacobi_stability_in_complex_and_product_coordinates finer bp domain geom z iz bad).1 φ sf cp ip)
  change coordinateToEuclidean (F z)=x at atZ
  rw [atZ,←eq] at no
  have src:coordinateToEuclidean (Q.position u)=X z:=ee
  have loc:=Q.at_a_curvature_regular_point_outside_actual_area_concentration_the_whole_material_spatial_trace_has_exactly_its_analytic_disk_germ finer bp normal iu (by simp only [Function.comp_apply];rw [src];exact track.curvature z iz) no
  change 𝓝[L] (coordinateToEuclidean (Q.position u))=_ at loc
  rw [eq] at loc
  have im:=track.at_each_mark_of_a_negative_test_cover_the_entire_spatial_image_has_exactly_the_germ_of_each_actual_disk finer bp normal domain geom trial x ⟨z,iz,atZ⟩ Q u iu eq
  rw [loc,←im]
  exact self_mem_nhdsWithin
/-- Any regular accumulation point of an actual leaf outside itself carries
true original area concentration, since otherwise the common trace has
just one genuine analytic disk germ there. -/
theorem SecondaryBlowdownAtlas.at_every_regular_spatial_accumulation_point_of_a_different_leaf_the_original_rescaled_surface_areas_concentrate
    {s:PaperSurface}{c:ℕ→s.carrier}{b:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)
    {S:Set E3}(A:SecondaryBlowdownAtlas s c b l S (secondaryMaterialTrace s c b l))
    {ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν){x:E3}(reg:x∈secondaryMaterialTrace s c b l\S)
    {y:E3}(acc:y∈closure (A.leaf x))(outside:y∉A.leaf x)(ys:y∉S)
    (bounded:∃R>0,∃B:ℝ,∀ᶠ i in (l:Filter ℕ),∀p:s.carrier,dist (coordinateToEuclidean (centeredCurvatureDilation s.position (c i) (b i) p)) y<R →
      surfaceCurvatureScale (centeredCurvatureDilation s.position (c i) (b i)) p≤B):
    y∈areaConcentrationSet (fun i V=>(ENNReal.ofReal (b i))^2*s.physicalRiemannianArea ((fun p=>coordinateToEuclidean (centeredCurvatureDilation s.position (c i) (b i) p)) ⁻¹' V)) (l:Filter ℕ) := by
  by_contra no
  let L:=secondaryMaterialTrace s c b l
  have sub:A.leaf x⊆L:=fun z iz=>(A.leaf_subset_regular reg iz).1
  have yr:y∈L\S:=⟨closure_minimal sub A.closedL acc,ys⟩
  let P:=A.patches y yr
  obtain ⟨r,rp,_,_,part⟩:=A.leaf_contains_patch_nbhd yr (A.mem_leaf_self y) P
  have atc:=P.disk.at_a_curvature_regular_point_outside_actual_area_concentration_the_whole_material_spatial_trace_has_exactly_its_analytic_disk_germ finer A.positive normal (mem_ball_self P.disk.positive)
    (by change ∃R>0,∃B:ℝ,∀ᶠ i in (l:Filter ℕ),∀p:s.carrier,dist _ (coordinateToEuclidean (P.disk.position 0))<R → _;rw [P.atCenter];exact bounded)
    (by change coordinateToEuclidean (P.disk.position 0)∉_;rwa [P.atCenter])
  have near:A.leaf y∈𝓝[L] y:=by
    change 𝓝[L] (coordinateToEuclidean (P.disk.position 0))=_ at atc
    rw [P.atCenter] at atc
    rw [atc,←P.normalizing_its_parameter_does_not_change_the_spatial_germ]
    change ∀ᶠ z:ℂ in 𝓝 0,coordinateToEuclidean (P.position z)∈A.leaf y
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) rp] with z iz
    exact (part z iz).1
  obtain ⟨d,dp,within⟩:=Metric.mem_nhdsWithin_iff.mp near
  obtain ⟨p,px,pd⟩:=Metric.mem_closure_iff.mp acc d dp
  have py:p∈A.leaf y:=within ⟨mem_ball'.mpr pd,sub px⟩
  exact outside (Relation.EqvGen.trans x p y px (Relation.EqvGen.symm y p py))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.RegularCenteredMaterialTrack.the_whole_negative_test_image_is_spatially_open_inside_the_full_original_material_trace
#print axioms TwoAxisHelicoid.Paper.SecondaryBlowdownAtlas.at_every_regular_spatial_accumulation_point_of_a_different_leaf_the_original_rescaled_surface_areas_concentrate
