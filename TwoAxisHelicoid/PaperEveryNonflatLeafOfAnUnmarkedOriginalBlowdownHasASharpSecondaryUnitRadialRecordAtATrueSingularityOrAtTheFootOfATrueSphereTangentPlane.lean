import TwoAxisHelicoid.PaperAnyNonflatLeafOfAnUnmarkedOriginalBlowdownForcesSuperlinearAmbientGrowthOfEveryEndConjugateInTheCentralNormalDirection
import TwoAxisHelicoid.PaperAtEveryAsymptoticallySharpUnitRadialConjugateRecordTheLimitIsItselfATrueCurvatureSingularityOrItsTangentUnitSpherePlaneIsGenuinelyFlat
import TwoAxisHelicoid.PaperSuperlinearOriginalGrowthAdmitsAsymptoticallyExactRadialRecordsWithUnitLinearEnvelopeAfterTwoPhysicalRescalings
import TwoAxisHelicoid.PaperRadialGrowthRecordsGiveOneMarkedSphereAndVanishingMarksAtTheOrigin
import TwoAxisHelicoid.PaperEveryBlowdownOfEveryUnmarkedOriginalSurfaceHasAGenuineCentralPlaneAndOneClosedSetOfParallelFlatHeights
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace Matrix
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- Any primary nonflat leaf of an unmarked original surface produces
another actual shrinking blowdown of that same surface with either a
genuine off-origin curvature point or a second genuine parallel plane. -/
theorem every_nonflat_leaf_of_an_unmarked_original_blowdown_yields_a_sharp_secondary_unit_record_at_a_genuine_singularity_or_at_the_foot_of_a_genuine_tangent_plane_to_the_unit_sphere
    (s:PaperSurface){a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(sh:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {n y:E3}(central:IsFlatBlowdownPlane A n 0)(yr:y∈L \ S)(gap:¬IsFlatBlowdownPlane A n (inner ℝ y n)):
    ∃(K:Set s.carrier)(Y R:s.carrier→RawSpatialCoordinates),IsCompact K ∧
      Continuous (coordinateToEuclidean ∘ R) ∧ (∀p,‖coordinateToEuclidean (R p)‖=1) ∧
      (∀p w,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p) w)) (coordinateToEuclidean (R p))=0) ∧
      (∀(p:ℂ→s.carrier)(u:ℂ),p u∉K → DifferentiableAt ℝ (s.position ∘ p) u →
        DifferentiableAt ℝ (Y ∘ p) u ∧ ∀w:ℂ,fderiv ℝ (Y ∘ p) u w= -(R (p u) ⨯₃ fderiv ℝ (s.position ∘ p) u w) ∧
        ‖coordinateToEuclidean (fderiv ℝ (Y ∘ p) u w)‖=‖coordinateToEuclidean (fderiv ℝ (s.position ∘ p) u w)‖) ∧
    ∃(d:ℕ→ℝ)(k:Ultrafilter ℕ)(T P:Set E3)(B:BlowdownRegularAtlas s d k T P),
      Tendsto d atTop (𝓝 0) ∧ (k:Filter ℕ)≤atTop ∧ (0:E3)∈T ∧
      (∀x∈T,∀V∈𝓝 x,∀C:ℝ,∀ᶠ i in atTop,∃p:s.carrier,d i • coordinateToEuclidean (s.position p)∈V ∧ C<surfaceCurvatureScale (fun q=>d i • s.position q) p) ∧
      (∀x∉T,∃V∈𝓝 x,∃C:ℝ,∀ᶠ i in atTop,∀p:s.carrier,d i • coordinateToEuclidean (s.position p)∈V → surfaceCurvatureScale (fun q=>d i • s.position q) p≤C) ∧
      (∀x∈P,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,d i • coordinateToEuclidean (s.position p)∈V) ∧
      (∀x∉P,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,d i • coordinateToEuclidean (s.position p)∉V) ∧
      ∃m x:E3,IsFlatBlowdownPlane B m 0 ∧ ‖x‖=1 ∧
        (x∈T ∨ ((x=m ∨ x= -m) ∧ IsFlatBlowdownPlane B m (inner ℝ x m))) ∧
        ∃(p:ℕ→s.carrier)(b:ℕ→ℝ),Tendsto b (k:Filter ℕ) (𝓝 0) ∧
          Tendsto (fun i=>d i • coordinateToEuclidean (s.position (p i))) (k:Filter ℕ) (𝓝 x) ∧
          Tendsto (fun i=>b i*inner ℝ n (d i • coordinateToEuclidean (Y (p i)))) (k:Filter ℕ) (𝓝 1):=by
  obtain ⟨K,Y,R,ck,rc,ru,ro,law⟩:=s.raw_end_physical_conjugate_and_spatial_normal
  obtain ⟨F,bc,D,_,eq⟩:=the_true_axial_companion_admits_a_global_cutoff_bounded_on_each_ambient_ball s ck Y (fun p u off der=>(law p u off der).1) n
  have nc:=any_nonflat_leaf_of_an_arbitrary_unmarked_original_blowdown_forces_superlinear_ambient_growth_for_every_cutoff_of_its_original_scalar_conormal_height s finer sh A blow regular hits outside central yr gap K Y R ck rc ru ro law F eq
  let X:=coordinateToEuclidean ∘ s.position
  obtain ⟨q,scale,b,e,positive,shrink,fast,slope,norm,mark,innerBound⟩:=superlinear_original_growth_has_a_unit_record_whose_inner_radial_mark_envelope_converges_to_slope_one X F bc nc
  let V:=fun i=>scale i • X (q i)
  obtain ⟨x,xunit,φ,inc,conv⟩:=(isCompact_sphere (0:E3) 1).tendsto_subseq
    (show ∀i,V i∈sphere (0:E3) 1 from fun i=>mem_sphere_zero_iff_norm.mpr (norm i))
  obtain ⟨ψ,T,P,k,more,_,_,origin,_,fine,blow',reg,ht,off,⟨B⟩,_⟩:=paper_raw_blowdown_regular_atlas s (scale ∘ φ) (fun i=>positive _) (shrink.comp inc.tendsto_atTop)
  let θ:=φ ∘ ψ
  let d:=scale ∘ θ
  have sd:Tendsto d atTop (𝓝 0):=shrink.comp (inc.comp more).tendsto_atTop
  obtain ⟨m,fc,_⟩:=every_actual_blowdown_of_an_unmarked_original_surface_has_a_central_plane_and_a_closed_parallel_flat_height_set s fine sd B blow' reg ht off
  have mcv:Tendsto (fun i=>b (θ i)*(d i*F (q (θ i)))) (k:Filter ℕ) (𝓝 1):=tendsto_const_nhds.congr (fun i=>(mark (θ i)).symm)
  have unit:‖x‖=1:=mem_sphere_zero_iff_norm.mp xunit
  have bf:Tendsto (b ∘ θ) (k:Filter ℕ) (𝓝 0):=(fast.comp (inc.comp more).tendsto_atTop).mono_left fine
  have ss:Tendsto (e ∘ θ) (k:Filter ℕ) (𝓝 1):=(slope.comp (inc.comp more).tendsto_atTop).mono_left fine
  have cv:Tendsto (fun i=>d i • X (q (θ i))) (k:Filter ℕ) (𝓝 x):=(conv.comp more.tendsto_atTop).mono_left fine
  have loc:=the_marked_unit_point_of_every_sharp_radial_record_is_itself_a_curvature_singularity_or_the_foot_of_a_genuine_unit_sphere_tangent_plane s fine sd B blow' reg ht off fc ck Y R law n F eq bf ss (fun i p=>innerBound (θ i) p) unit (q ∘ θ) cv mcv
  refine ⟨K,Y,R,ck,rc,ru,ro,law,d,k,T,P,B,sd,fine,origin,blow',reg,ht,off,m,x,fc,unit,loc,q ∘ θ,b ∘ θ,bf,cv,?_⟩
  have nz:x≠0:=fun h=>by rw [h,norm_zero] at unit;norm_num at unit
  have eq':=original_observations_agree_beyond_a_ball_at_every_nonzero_shrinking_limit X eq B.positive (sd.mono_left fine) nz cv
  apply mcv.congr'
  filter_upwards [eq'] with i hi
  change b (θ i)*(d i*F (q (θ i)))=b (θ i)*inner ℝ n (d i • coordinateToEuclidean (Y (q (θ i))))
  rw [hi,real_inner_smul_right]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_nonflat_leaf_of_an_unmarked_original_blowdown_yields_a_sharp_secondary_unit_record_at_a_genuine_singularity_or_at_the_foot_of_a_genuine_tangent_plane_to_the_unit_sphere
