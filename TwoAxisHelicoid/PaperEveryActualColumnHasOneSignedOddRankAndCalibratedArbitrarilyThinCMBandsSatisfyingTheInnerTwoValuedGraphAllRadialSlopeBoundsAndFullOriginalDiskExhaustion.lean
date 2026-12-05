import TwoAxisHelicoid.PaperAnArbitrarilyThinTrueColumnCMBandAutomaticallyCarriesTheRequiredColdingMinicozziInnerTwoValuedGraphWithItsActualConeAndOscillationBounds
import TwoAxisHelicoid.PaperOverTheWholeClosedPhysicalAnnulusAboutATrueNonzeroSingularityAllGenuineOriginalSamplesOfEveryLowCMBandHaveArbitrarilySmallUnorientedNormalTiltUniformlyInThePolarAngle
import TwoAxisHelicoid.PaperInEveryGenuineSufficientlyThinCMColumnBandBothTheMainGraphAndEveryInterleavingOriginalGraphHaveTheRequiredUniformRadialLipschitzBounds
import TwoAxisHelicoid.OtherHalfStep2Trap
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace
open scoped Topology RealInnerProductSpace
theorem every_genuine_nonzero_column_has_exhaustive_colding_minicozzi_bands_on_one_actual_disk_with_the_required_calibrated_inner_two_valued_graph_radial_lipschitz_normals_and_outer_boundary_margin
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    {a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(shr:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (sing:∀z∈S,∀V∈𝓝 z,∀K:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      K<surfaceCurvatureScale (fun w=>a i • s.position w) p)
    (regular:∀z∉S,∃V∈𝓝 z,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun w=>a i • s.position w) p≤B)
    (hits:∀z∈L,∀V∈𝓝 z,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (miss:∀z∉L,∃V∈𝓝 z,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {z m:E3}{c:ℝ}(nz:z≠0)(zs:z∈S)(level:inner ℝ z m=c)(flat:IsFlatBlowdownPlane A m c)
    {R:ℝ}(Rp:0<R)(Rs:R<‖z‖/16):
    ∃(b d e:ℝ)(j:ℕ),0<b ∧ b≤R ∧ 0<d ∧ (e=1 ∨ e= -1) ∧ Odd j ∧
      (∀r∈Ioc (0:ℝ) d,HasBasedMaterialMonodromyAtRealRay s N a l z flat.1 r e j) ∧
      ∀ρ∈Ioc (0:ℝ) d,∀H>0,H≤otherHalfLemmaBHMax ρ/2 →
      ∃lo>0,3*lo≤2*ρ ∧ otherHalfCs*lo≤ρ/4 ∧ otherHalfCs*lo≤H/4 ∧ ∀ε>0,∃μ>0,μ≤ε ∧ μ≤H/4 ∧
      let X:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
      let Y:=fun i (p:s.carrier)=>signedTrueColumnCartesianFrame flat.1 e (X i p-z)
      ∀ᶠ i in (l:Filter ℕ),(∃p:s.carrier,dist (X i p) z<b) ∧
        ∀p:s.carrier,dist (X i p) z<b → ∃T∈Ioo (4*R) (5*R),
        let V:=connectedComponentIn ((X i) ⁻¹' ball (X i p) T) p
        p∈V ∧ ThinSlabVerticalDisk s.carrier (fun q=>a i • s.position q-a i • s.position p) V (T/2) 2 ∧
          (∀q:s.carrier,dist (X i q) z<b → q∈V) ∧ (∀q∈frontier V,4*ρ<dist (coordinateToEuclidean (Y i q)) 0) ∧
          ∃(u:ℝ×ℝ→ℝ)(g:Fin j→ℝ×ℝ→ℝ),
          OtherHalfOrderedSheets lo (2*ρ) 0 (10*Real.pi) u g ∧ OtherHalfTwoValuedGraph lo ((0+10*Real.pi)/2-Real.pi) u ∧
          (∀x∈Icc lo (2*ρ) ×ˢ Icc 0 (10*Real.pi+2*Real.pi),|u x|<μ ∧ ∃q∈V,Y i q=otherHalfBandMap (x.1,x.2,u x)) ∧
          (∀t:Fin j,∀x∈otherHalfBandStrip lo (2*ρ) 0 (10*Real.pi),∃q∈V,Y i q=otherHalfBandMap (x.1,x.2,g t x)) ∧
          (∀q:s.carrier,Y i q∈otherHalfBandSpace lo (2*ρ) 0 (10*Real.pi) u →
            ∃t:Fin j,∃x∈otherHalfBandStrip lo (2*ρ) 0 (10*Real.pi),Y i q=otherHalfBandMap (x.1,x.2,g t x)) ∧
          (∀φ∈Icc (0:ℝ) (10*Real.pi+2*Real.pi),∀r∈Icc lo (2*ρ),∀r'∈Icc lo (2*ρ),
            |u (r,φ)-u (r',φ)|≤(1/100:ℝ)*|r-r'|) ∧
          (∀t:Fin j,∀φ∈Ioo (0:ℝ) (10*Real.pi),∀r∈Ioo lo (2*ρ),∀r'∈Ioo lo (2*ρ),
            |g t (r,φ)-g t (r',φ)|≤(1/100:ℝ)*|r-r'|) ∧
          ∀q:s.carrier,∀r∈Icc lo (2*ρ),∀φ h:ℝ,|h|<μ → Y i q=otherHalfBandMap (r,φ,h) →
            surfaceCurvatureScale s.position q<(1/400:ℝ)*a i ∧
            (‖N (coordinateToEuclidean (s.position q))-m‖<1/400 ∨ ‖N (coordinateToEuclidean (s.position q))+m‖<1/400):=by
  obtain ⟨b₀,d₀,e,j,bp,br,d₀p,db,sg,odd,owner,bands⟩:=at_every_genuine_nonzero_column_one_signed_odd_rank_gives_exhaustive_colding_minicozzi_bands_in_the_same_actual_original_disk_containing_all_nearby_material_with_its_entire_frontier_far_from_the_column s normal finer shr A sing regular hits miss nz zs level flat Rp Rs
  let d:=d₀/4
  have dp:0<d:=by dsimp only [d];positivity
  have dd:d≤d₀:=by dsimp only [d];linarith only [d₀p]
  refine ⟨b₀,d,e,j,bp,br,dp,sg,odd,fun r hr=>(owner r ⟨hr.1,hr.2.trans dd⟩).1,?_⟩
  intro ρ hr H Hp _Hmax
  have rp:=hr.1
  have bd:4*ρ≤d₀:=by have q:=hr.2;change ρ≤d₀/4 at q;linarith only [q]
  have small:2*ρ<‖z‖:=by linarith only [bd,db,br,Rs,rp,norm_nonneg z]
  have cs:0<otherHalfCs:=lt_trans (by norm_num) otherHalfCs_gt_two
  let lo:=min (ρ/4) (min (ρ/(4*otherHalfCs)) (H/(4*otherHalfCs)))
  have lp:0<lo:=lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have lr:lo≤ρ/4:=min_le_left _ _
  have lsmall:3*lo≤2*ρ:=by linarith only [lr,rp]
  have c1:otherHalfCs*lo≤ρ/4:=by
    have le:lo≤ρ/(4*otherHalfCs):=(min_le_right _ _).trans (min_le_left _ _)
    have h:=(le_div_iff₀ (by positivity:0<4*otherHalfCs)).mp le
    linarith only [h]
  have c2:otherHalfCs*lo≤H/4:=by
    have le:lo≤H/(4*otherHalfCs):=(min_le_right _ _).trans (min_le_right _ _)
    have h:=(le_div_iff₀ (by positivity:0<4*otherHalfCs)).mp le
    linarith only [h]
  refine ⟨lo,lp,lsmall,c1,c2,?_⟩
  intro ε ep
  obtain ⟨η,ηp,tube⟩:=a_single_thin_height_window_over_the_complete_closed_punctured_annulus_of_a_genuine_nonzero_column_controls_the_unoriented_original_normal_and_curvature_of_every_point_in_each_true_colding_minicozzi_band s normal finer shr A sing regular hits miss nz zs level flat lp small (by norm_num:0<(1/400:ℝ))
  let μ:=min ε (min (H/4) (min η (min lo (otherHalfEpsS*lo))))
  have μp:0<μ:=lt_min ep (lt_min (by positivity) (lt_min ηp (lt_min lp (mul_pos otherHalfEpsS_pos lp))))
  have μeps:μ≤ε:=min_le_left _ _
  have μH:μ≤H/4:=(min_le_right _ _).trans (min_le_left _ _)
  have μη:μ≤η:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have μl : μ ≤ min lo (otherHalfEpsS*lo):=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨μ,μp,μeps,μH,?_⟩
  intro X Y
  have band:=bands lo (2*ρ) lp (by linarith only [lr,rp]) (by linarith only [bd,rp]) 5 (by norm_num) μ μp
  rw [show 2*Real.pi*5=10*Real.pi by ring] at band
  filter_upwards [band,tube] with i mat tilt
  refine ⟨mat.1,?_⟩
  intro p near
  obtain ⟨T,Tlim,pin,disk,body,front,u,g,sheets,top,mid,full⟩:=mat.2 p near
  have two:OtherHalfTwoValuedGraph lo ((0+10*Real.pi)/2-Real.pi) u:=a_sufficiently_thin_colding_minicozzi_band_on_the_physical_column_supplies_the_inner_two_valued_graph_with_the_required_cone_and_oscillation_bounds sheets.band lsmall (by simp) (μl.trans (min_le_left _ _))
    (by have low:=μl.trans (min_le_right _ _);nlinarith only [low,mul_pos otherHalfEpsS_pos lp]) (fun x hx=>(top x hx).1.le)
  have tilt':=fun (q:s.carrier)(r:ℝ)(rr:r∈Icc lo (2*ρ))(φ h:ℝ)(hs:|h|<μ)=>tilt e sg q r rr φ h (hs.trans_le μη)
  have lip:=the_main_graph_and_every_intermediate_sheet_of_an_arbitrarily_thin_physical_column_band_have_uniformly_small_radial_lipschitz_constants_in_their_entire_actual_domains s normal (A.positive i) flat.1 sg z (by norm_num:0<(1/400:ℝ)) (by norm_num) sheets
    (fun q r rr φ h hs eq=>((tilt' q r rr φ h hs eq).2).imp le_of_lt le_of_lt)
    (fun x hx=>⟨(top x hx).1,by obtain ⟨q,_,eq⟩:=(top x hx).2;exact ⟨q,eq⟩⟩)
    (fun t x hx=>by obtain ⟨q,_,eq⟩:=mid t x hx;exact ⟨q,eq⟩)
  rw [show 4*(1/400:ℝ)=1/100 by norm_num] at lip
  exact ⟨T,Tlim,pin,disk,body,fun q hq=>(by linarith only [bd,db,br,Rp]:4*ρ≤3*R).trans_lt (front q hq),u,g,sheets,two,top,mid,full,lip.1,lip.2,tilt'⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_genuine_nonzero_column_has_exhaustive_colding_minicozzi_bands_on_one_actual_disk_with_the_required_calibrated_inner_two_valued_graph_radial_lipschitz_normals_and_outer_boundary_margin
