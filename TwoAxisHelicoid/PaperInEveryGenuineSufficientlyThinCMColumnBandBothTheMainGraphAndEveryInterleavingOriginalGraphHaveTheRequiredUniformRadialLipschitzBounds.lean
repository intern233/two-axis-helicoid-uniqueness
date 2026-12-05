import TwoAxisHelicoid.PaperEveryContinuousRadialSectionOfATrueOriginalCMBandWithNearlyPolarNormalsIsAUniformlySmallLipschitzFunctionOfPhysicalRadiusEvenAtItsTwoEndpoints
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Function Metric Complex InnerProductSpace
open scoped Topology RealInnerProductSpace
theorem the_main_graph_and_every_intermediate_sheet_of_an_arbitrarily_thin_physical_column_band_have_uniformly_small_radial_lipschitz_constants_in_their_entire_actual_domains
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){a:ℝ}(ap:0<a){m:E3}(unit:‖m‖=1)
    {e:ℝ}(sg:e=1 ∨ e= -1)(z:E3){δ:ℝ}(dp:0<δ)(ds:δ≤1/4)
    {lo hi α β η:ℝ}{j:ℕ}{u:ℝ×ℝ→ℝ}{g:Fin j→ℝ×ℝ→ℝ}(sheet:OtherHalfOrderedSheets lo hi α β u g):
    let X:=fun q:s.carrier=>a • coordinateToEuclidean (s.position q)
    let Y:=fun q:s.carrier=>signedTrueColumnCartesianFrame unit e (X q-z)
    (∀q:s.carrier,∀r∈Icc lo hi,∀φ h:ℝ,|h|<η → Y q=otherHalfBandMap (r,φ,h) →
      ‖N (coordinateToEuclidean (s.position q))-m‖≤δ ∨ ‖N (coordinateToEuclidean (s.position q))+m‖≤δ) →
    (∀x∈Icc lo hi ×ˢ Icc α (β+2*Real.pi),|u x|<η ∧ ∃q:s.carrier,Y q=otherHalfBandMap (x.1,x.2,u x)) →
    (∀t:Fin j,∀x∈otherHalfBandStrip lo hi α β,∃q:s.carrier,Y q=otherHalfBandMap (x.1,x.2,g t x)) →
    (∀φ∈Icc α (β+2*Real.pi),∀r∈Icc lo hi,∀r'∈Icc lo hi,|u (r,φ)-u (r',φ)|≤(4*δ)*|r-r'|) ∧
      ∀t:Fin j,∀φ∈Ioo α β,∀r∈Ioo lo hi,∀r'∈Ioo lo hi,|g t (r,φ)-g t (r',φ)|≤(4*δ)*|r-r'|:=by
  intro X Y tilt primary middle
  have forward(φ:ℝ):Continuous (fun t:ℝ=>(t,φ)):=continuous_id.prodMk continuous_const
  constructor
  · intro φ hp
    apply any_continuous_radial_colding_minicozzi_band_section_made_of_genuine_original_material_with_nearly_polar_normals_has_height_lipschitz_constant_at_most_four_times_the_normal_error s normal ap unit sg z φ dp ds _
    · exact sheet.band.continuousU.comp (forward φ).continuousOn (fun x hx=>⟨hx,hp⟩)
    · intro r hr
      obtain ⟨lim,q,eq⟩:=primary (r,φ) ⟨hr,hp⟩
      exact ⟨q,eq,tilt q r hr φ _ lim eq⟩
  · intro t φ hp v hv w hw
    let l:=min v w
    let h:=max v w
    have sub:Icc l h⊆Ioo lo hi:=fun r hr=>⟨(lt_min hv.1 hw.1).trans_le hr.1,hr.2.trans_lt (max_lt hv.2 hw.2)⟩
    apply any_continuous_radial_colding_minicozzi_band_section_made_of_genuine_original_material_with_nearly_polar_normals_has_height_lipschitz_constant_at_most_four_times_the_normal_error s normal ap unit sg z φ dp ds (L:=l) (U:=h) _
      ((sheet.continuousG t).comp (forward φ).continuousOn (fun x hx=>⟨sub hx,hp⟩)) _ v ⟨min_le_left _ _,le_max_left _ _⟩ w ⟨min_le_right _ _,le_max_right _ _⟩
    intro r hr
    have lim:=sub hr
    have rr:r∈Icc lo hi:=⟨lim.1.le,lim.2.le⟩
    have both:=sheet.between t (r,φ) ⟨lim,hp⟩
    have top:=abs_lt.mp (primary (r,φ) ⟨rr,hp.1.le,by linarith only [hp.2,Real.pi_pos]⟩).1
    have bot:=abs_lt.mp (primary (r,φ+2*Real.pi) ⟨rr,by linarith only [hp.1,Real.pi_pos],by linarith only [hp.2]⟩).1
    have low:|g t (r,φ)|<η:=abs_lt.mpr ⟨bot.1.trans both.1,both.2.trans top.2⟩
    obtain ⟨q,eq⟩:=middle t (r,φ) ⟨lim,hp⟩
    exact ⟨q,eq,tilt q r rr φ _ low eq⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_main_graph_and_every_intermediate_sheet_of_an_arbitrarily_thin_physical_column_band_have_uniformly_small_radial_lipschitz_constants_in_their_entire_actual_domains
