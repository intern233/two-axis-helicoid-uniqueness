import TwoAxisHelicoid.PaperNoFiniteCollectionOfSignedNodalPlanarSheetsCanCoverAnyActualFixedDirectionIdealLevelWindow
import TwoAxisHelicoid.PaperEveryPrescribedConnectedOriginalEndChartRealizesOneOrientedPhysicalCompanion
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Function Metric InnerProductSpace
open scoped Topology Manifold ContDiff RealInnerProductSpace

/-- Every specified *physical* direction on an arbitrary true round
end obstructs finite signed sheet coverage of every far ideal level
window. Both the full complex height and its orientation are obtained
from the original surface, with no prescribed choice of normal axis,
conjugate, regular value, or sheet degree. -/
theorem each_prescribed_unit_physical_direction_on_a_genuine_round_end_rules_out_finite_signed_sheet_coverage_of_every_ideal_level_window
    (s:PaperSurface){M:Set E3}(hs:s.image=M)(j:s.carrier≃ₜM)(jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    {N:E3→E3}(normal:IsGeometricUnitNormalField M N){S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S)
    (d:OpenPartialHomeomorph M ℂ){r R:ℝ}(rp:0<r)(rR:r<R)
    (ad:letI:=S;d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)(target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R})
    (cofinal:∀ K : Set M, IsCompact K → ∃ t > r, ∀ z : ℂ, r < ‖z‖ → ‖z‖ < t → d.symm z ∉ K)
    (m:E3)(unit:‖m‖=1):
    ∃t∈Ioc r R,∀(c:ℝ)(u:ℂ),‖u‖=r→∀V∈𝓝 u,∀b B:ℝ,r<b→
    ∀{ι:Type*}[Finite ι](f:ι→Schoenflies.Plane→ℂ),
    (∀i,IsOpenEmbedding (f i))→(∀i,range (f i)⊆{z:ℂ|r<‖z‖ ∧ ‖z‖<t})→
    (∀i,((connectedComponentIn {p:Schoenflies.Plane | c < inner ℝ m (d.symm (f i p):E3)}) '' {p | c < inner ℝ m (d.symm (f i p):E3)}).Finite)→
    (∀i,((connectedComponentIn {p:Schoenflies.Plane | inner ℝ m (d.symm (f i p):E3) < c}) '' {p | inner ℝ m (d.symm (f i p):E3) < c}).Finite)→
    ¬∀z∈V,r<‖z‖→‖z‖< min t b→B<‖(d.symm z:E3)‖→inner ℝ m (d.symm z:E3)=c→∃i,z∈range (f i):=by
  obtain ⟨K,Y,V,ck,vc,vu,vo,law⟩:=s.raw_end_physical_conjugate_and_spatial_normal
  obtain ⟨b,rb,endK⟩:=cofinal (j '' K) (ck.image j.continuous)
  let t:=min b R
  have rt:r<t:=lt_min rb rR
  let A:Set ℂ:={z|r<‖z‖ ∧ ‖z‖<t}
  have op:IsOpen A:=(isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have atarget:A⊆d.target:=by rw [target];exact fun z hz=>⟨hz.1,hz.2.trans_le (min_le_right _ _)⟩
  have endA(z:ℂ)(hz:z∈A):j.symm (d.symm z)∉K:=by
    intro bad
    exact endK z hz.1 (hz.2.trans_le (min_le_left _ _)) ⟨_,bad,j.apply_symm_apply _⟩
  obtain ⟨σ,sgn,an⟩:=every_prescribed_original_connected_complex_end_chart_realizes_the_same_material_companion
    s hs j jp normal hS d ad op (complex_open_annulus_isPreconnected rp.le) atarget K Y V vc vu vo law endA
  let W:=fun z:ℂ=>inner ℝ m (coordinateToEuclidean (Y (j.symm (d.symm z))))
  let H:=fun z:ℂ=>((inner ℝ m (d.symm z:E3):ℝ):ℂ)+I*((σ*W z:ℝ):ℂ)
  have re(z:ℂ):(H z).re=inner ℝ m (d.symm z:E3):=by simp [H]
  refine ⟨t,⟨rt,min_le_right _ _⟩,?_⟩
  intro c u hu O hO b B rb ι _ f emb sub pos neg cover
  apply no_finite_family_of_planar_patches_with_finite_signed_nodal_domains_covers_one_actual_ideal_height_window
    s hs j jp normal hS d rp rR ad target cofinal t rt (min_le_right _ _) m unit H (an m) (fun z _ _=>re z)
    c u hu O hO b B rb f emb sub _ _ cover
  · simpa only [re] using pos
  · simpa only [re] using neg
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.each_prescribed_unit_physical_direction_on_a_genuine_round_end_rules_out_finite_signed_sheet_coverage_of_every_ideal_level_window
