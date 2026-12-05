import TwoAxisHelicoid.PaperEveryClosedConnectedNoncompactOriginalMaterialSetCutsSomeCofinalEndNeighborhoodIntoSimplyConnectedOpenRegions
import TwoAxisHelicoid.PaperAnUnboundedImaginaryPartOfAnyNonconstantHolomorphicOriginalEndCoordinateHasAClosedConnectedNoncompactPhysicalLevelOutsideTheChosenCore
import TwoAxisHelicoid.PaperOnePhysicalCompanionGivesAllOrientedHolomorphicHeightsOnTheActualOriginalEnd
import TwoAxisHelicoid.PaperTheWholeOriginalConjugateVectorHasACompactCutoffPreservingItsExactPhysicalEndLaw
import TwoAxisHelicoid.PaperHeightLevelDomains
import TwoAxisHelicoid.PaperFluxHeightLinearAlgebra
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex Matrix InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace
/-- In any direction with unbounded exterior companion height, a genuine
closed noncompact level cuts a cofinal physical end neighborhood into simply
connected components. The same vector companion works in every direction. -/
theorem one_genuine_original_companion_has_a_closed_noncompact_constant_level_cutting_the_end_into_simply_connected_regions_in_every_unbounded_direction (s:PaperSurface):
    ∃(K:Set s.carrier)(Y R:s.carrier→RawSpatialCoordinates),IsCompact K ∧
      Continuous (coordinateToEuclidean ∘ R) ∧ (∀q,‖coordinateToEuclidean (R q)‖=1) ∧
      (∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (coordinateToEuclidean (R q))=0) ∧
      (∀(p:ℂ→s.carrier)(u:ℂ),p u∉K→DifferentiableAt ℝ (s.position ∘ p) u→
        DifferentiableAt ℝ (Y ∘ p) u ∧ ∀v:ℂ,fderiv ℝ (Y ∘ p) u v= -(R (p u) ⨯₃ fderiv ℝ (s.position ∘ p) u v) ∧
          ‖coordinateToEuclidean (fderiv ℝ (Y ∘ p) u v)‖=‖coordinateToEuclidean (fderiv ℝ (s.position ∘ p) u v)‖) ∧
      ∀n:E3,‖n‖=1→
        (∃D B:ℝ,∀q:s.carrier,D≤‖coordinateToEuclidean (s.position q)‖→|inner ℝ (coordinateToEuclidean (Y q)) n|≤B) ∨
        ∃(A J:Set s.carrier)(c:ℝ),IsCompact J ∧ IsClosed A ∧ IsConnected A ∧ ¬IsCompact A ∧
          (∀q∈A,inner ℝ (coordinateToEuclidean (Y q)) n=c) ∧
          ∀p∈Jᶜ\A,IsSimplyConnected (connectedComponentIn (Jᶜ\A) p):=by
  classical
  obtain ⟨K,Y,R,kc,rc,ru,ro,law,T,cm,charts,an⟩:=s.original_end_has_one_physical_companion_and_simultaneously_holomorphic_heights
  refine ⟨K,Y,R,kc,rc,ru,ro,law,?_⟩
  intro n nu
  by_cases bounded:∃D B:ℝ,∀q:s.carrier,D≤‖coordinateToEuclidean (s.position q)‖→|inner ℝ (coordinateToEuclidean (Y q)) n|≤B
  · exact Or.inl bounded
  right
  push Not at bounded
  let X:=coordinateToEuclidean ∘ s.position
  let V:=coordinateToEuclidean ∘ Y
  have xc:Continuous X:=coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous
  obtain ⟨d,region⟩:=(kc.image xc).isBounded.subset_closedBall (0:E3)
  obtain ⟨_,Y₀,b,_,_,_,_,agreement,caps,_,_⟩:=the_entire_true_material_conjugate_has_a_locally_bounded_vector_cutoff_with_unchanged_end_differentials s kc Y R law
  let r:=max d b+1
  have dr:d<r:=by dsimp only [r];linarith only [le_max_left d b]
  have br:b≤r:=by dsimp only [r];linarith only [le_max_right d b]
  have off(q:s.carrier)(far:r≤‖X q‖):q∉K:=fun h=>((dr.trans_le far).not_ge (mem_closedBall_zero_iff.mp (region (mem_image_of_mem X h))))
  let W:=fun q:s.carrier=>((inner ℝ n (X q):ℝ):ℂ)+I*((inner ℝ n (V q):ℝ):ℂ)
  let G:=fun q:s.carrier=> -I*W q
  have realG(q:s.carrier):(G q).re=inner ℝ (V q) n:=by simp [G,W,real_inner_comm n]
  have imagG(q:s.carrier):(G q).im= -(inner ℝ n (X q)):=by simp [G,W]
  let frame:HelicoidSpatialFrame:=⟨referencePlaneFrameMap nu,referencePlaneFrameMap_orthogonal nu,0⟩
  have framed(x:Fin 3→ℝ):frame.homeo x 2=inner ℝ n (coordinateToEuclidean x):=by
    change (0+referencePlaneFrameMap nu x:Fin 3→ℝ) 2=_
    rw [zero_add,referencePlaneFrameMap_apply];rfl
  let e:=fun q:s.carrier=>@chartAt ℂ _ s.carrier _ T q
  have src(q:s.carrier):q∈(e q).source:=T.mem_chart_source q
  have ga(q:s.carrier)(far:r≤‖X q‖):AnalyticAt ℂ (G ∘ (e q).symm) (e q q):=analyticAt_const.mul (an n q (off q far))
  have germs(q:s.carrier)(far:r < ‖X q‖):∃f:OpenPartialHomeomorph s.carrier ℂ,q∈f.source ∧ AnalyticAt ℂ (G ∘ f.symm) (f q) ∧ ¬∀ᶠ z in 𝓝 (f q),G (f.symm z)=G q:=by
    refine ⟨e q,src q,ga q far.le,?_⟩
    intro constant
    apply s.frame_height_no_local_max frame q
    filter_upwards [((e q).continuousAt (src q)).eventually constant,(e q).open_source.mem_nhds (src q)] with z equal mem
    have both:=congrArg Complex.im equal
    rw [(e q).left_inv mem,imagG,imagG,neg_inj] at both
    simpa only [framed,X,Function.comp_apply] using both.le
  have cg:ContinuousOn G {q|r≤‖X q‖}:=by
    intro q far
    have low:=((ga q far).continuousAt.comp ((e q).continuousAt (src q)))
    apply ContinuousAt.continuousWithinAt
    apply low.congr
    filter_upwards [(e q).open_source.mem_nhds (src q)] with p hp
    simp only [Function.comp_apply,(e q).left_inv hp]
  obtain ⟨B,cap⟩:=caps r
  have sphere(q:s.carrier)(eq:‖X q‖=r):|(G q).re|≤B:=by
    rw [realG]
    have top:=cap q eq.le
    rw [agreement _ (br.trans eq.ge)] at top
    exact (abs_real_inner_le_norm (V q) n).trans (by rw [nu,mul_one];exact top)
  have unbounded(P:ℝ):∃q,r≤‖X q‖ ∧ P < |(G q).re|:=by
    obtain ⟨q,fq,high⟩:=bounded r P
    exact ⟨q,fq,(realG q).symm ▸ high⟩
  obtain ⟨A,c,cl,conn,nc,level⟩:=an_unbounded_component_of_a_holomorphic_end_coordinate_has_a_closed_connected_noncompact_material_level_away_from_the_core (fun q=>‖X q‖) xc.norm r G cg B sphere unbounded germs
  obtain ⟨J,jc,cuts⟩:=every_closed_connected_noncompact_original_material_set_cuts_a_cofinal_end_neighborhood_into_simply_connected_open_regions s cl conn nc
  exact ⟨A,J,c,jc,cl,conn,nc,fun q hq=>(realG q).symm.trans (level q hq).2,cuts⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.one_genuine_original_companion_has_a_closed_noncompact_constant_level_cutting_the_end_into_simply_connected_regions_in_every_unbounded_direction
