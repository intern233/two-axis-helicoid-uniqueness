import TwoAxisHelicoid.PaperAnExhaustiveActualMaterialTurnGapArrayInOneOriginalDiskFulfilsTheTwoCMInclusionHypothesesAndExhaustsTheEntireAmbientOpenCMBandOfThatDisk
import TwoAxisHelicoid.PaperEverySufficientlyCloseMaterialSeedAtAGenuineNonzeroSingularityCentersAGenuineOriginalDiskWithAllNearbySamplesInsideAndItsEntireFrontierUniformlyFarFromTheSpatialSingularity
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace
open scoped Topology RealInnerProductSpace
theorem at_every_genuine_nonzero_column_one_signed_odd_rank_gives_exhaustive_colding_minicozzi_bands_in_the_same_actual_original_disk_containing_all_nearby_material_with_its_entire_frontier_far_from_the_column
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
    ∃(b d e:ℝ)(j:ℕ),0<b ∧ b≤R ∧ 0<d ∧ d<b ∧ (e=1 ∨ e= -1) ∧ Odd j ∧
      (∀r∈Ioc (0:ℝ) d,HasBasedMaterialMonodromyAtRealRay s N a l z flat.1 r e j ∧
        ∀e':ℝ,∀j':ℕ,(e'=1 ∨ e'= -1) → HasBasedMaterialMonodromyAtRealRay s N a l z flat.1 r e' j' → e'=e ∧ j'=j) ∧
      ∀lo hi:ℝ,0<lo → lo<hi → hi≤d → ∀B:ℝ,0<B → ∀ε>0,
      let X:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
      let Y:=fun i (p:s.carrier)=>signedTrueColumnCartesianFrame flat.1 e (X i p-z)
      ∀ᶠ i in (l:Filter ℕ),(∃p:s.carrier,dist (X i p) z<b) ∧
        ∀p:s.carrier,dist (X i p) z<b → ∃T∈Ioo (4*R) (5*R),
        let V:=connectedComponentIn ((X i) ⁻¹' ball (X i p) T) p
        p∈V ∧ ThinSlabVerticalDisk s.carrier (fun q=>a i • s.position q-a i • s.position p) V (T/2) 2 ∧
          (∀q:s.carrier,dist (X i q) z<b → q∈V) ∧
          (∀q∈frontier V,3*R<dist (coordinateToEuclidean (Y i q)) 0) ∧
          ∃(u:ℝ×ℝ→ℝ)(g:Fin j→ℝ×ℝ→ℝ),OtherHalfOrderedSheets lo hi 0 (2*Real.pi*B) u g ∧
          (∀x∈Icc lo hi ×ˢ Icc 0 (2*Real.pi*B+2*Real.pi),|u x|<ε ∧ ∃q∈V,Y i q=otherHalfBandMap (x.1,x.2,u x)) ∧
          (∀t:Fin j,∀x∈otherHalfBandStrip lo hi 0 (2*Real.pi*B),∃q∈V,Y i q=otherHalfBandMap (x.1,x.2,g t x)) ∧
          ∀q:s.carrier,Y i q∈otherHalfBandSpace lo hi 0 (2*Real.pi*B) u →
            ∃t:Fin j,∃x∈otherHalfBandStrip lo hi 0 (2*Real.pi*B),Y i q=otherHalfBandMap (x.1,x.2,g t x):=by
  obtain ⟨R₀,e,j,R₀p,sg,odd,owner,panels⟩:=a_genuine_nonzero_column_has_one_unique_signed_odd_return_rank_and_every_compact_polar_rectangle_in_its_punctured_annulus_contains_an_arbitrarily_thin_original_spiral_with_exactly_that_many_exhaustive_ordered_material_sheets_in_its_whole_turn_gap s normal finer shr A sing regular hits miss nz zs level flat
  obtain ⟨b,bp,br,disk⟩:=about_a_genuine_nonzero_singularity_every_close_enough_actual_center_at_every_late_scale_has_one_cut_original_disk_containing_all_nearby_material_with_its_entire_frontier_uniformly_far_from_the_singularity s A.positive shr nz (sing z zs) Rp Rs
  let d:=min R₀ (b/3)
  have ds:0<d:=lt_min R₀p (by positivity)
  have bd:d≤b/3:=min_le_right _ _
  have rd:d≤R₀:=min_le_left _ _
  refine ⟨b,d,e,j,bp,br,ds,by linarith only [bd,bp],sg,odd,fun r hr=>owner r ⟨hr.1,hr.2.trans rd⟩,?_⟩
  intro lo hi lp lh hd B Bp ε ep X Y
  let η:=min ε (b/3)
  have ηp:0<η:=lt_min ep (by positivity)
  have bs:hi+η≤b:=by linarith only [min_le_right ε (b/3),hd,bd,bp]
  have close:=sing z zs _ (ball_mem_nhds z bp) 0
  filter_upwards [finer close,finer disk,panels lo hi lp lh.le (hd.trans rd) B Bp.le η ηp] with i hnear chosen ⟨G,g,emb,main,proj,turn⟩
  obtain ⟨p₀,within,_⟩:=hnear
  refine ⟨⟨p₀,mem_ball.mp within⟩,?_⟩
  intro p near
  obtain ⟨T,Tlim,pin,prop,inside,bdy⟩:=chosen p near
  let V:=connectedComponentIn ((X i) ⁻¹' ball (X i p) T) p
  have xi:Continuous (X i):=(Homeomorph.smulOfNeZero (a i) (A.positive i).ne').continuous.comp (surfaceCartesianEquiv.symm.continuous.comp s.closedEmbedding.continuous)
  obtain ⟨u,g',array,entry,middle,all⟩:=an_exhaustive_turn_gap_array_of_actual_polar_graphs_in_one_captured_disk_gives_the_ordered_colding_minicozzi_sheets_and_exactly_covers_all_material_in_the_ambient_open_band (X i) xi (z:=z) flat.1 sg lp lh Bp bs (V:=V) inside G g emb.continuous (fun x hx=>⟨(main x hx).1,level ▸ (main x hx).2.1⟩) (fun t k=>(proj t k).1) turn
  have norm:=(the_signed_true_plane_frame_at_a_column_preserves_every_physical_distance_and_its_radian_fibers_are_exactly_the_colding_minicozzi_band_map flat.1 sg).2.1
  refine ⟨T,Tlim,pin,prop,inside,?_,u,g',array,?_,middle,all⟩
  · intro q qf
    change 3*R<dist (coordinateToEuclidean (signedTrueColumnCartesianFrame flat.1 e (X i q-z))) 0
    rw [dist_zero_right,norm,←dist_eq_norm]
    exact bdy q qf
  · intro x hx
    exact ⟨(entry x hx).1.trans_le (min_le_left _ _),(entry x hx).2⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.at_every_genuine_nonzero_column_one_signed_odd_rank_gives_exhaustive_colding_minicozzi_bands_in_the_same_actual_original_disk_containing_all_nearby_material_with_its_entire_frontier_far_from_the_column
