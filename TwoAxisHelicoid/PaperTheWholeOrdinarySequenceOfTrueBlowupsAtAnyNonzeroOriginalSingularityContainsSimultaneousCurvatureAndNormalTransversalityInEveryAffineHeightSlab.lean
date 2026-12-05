import TwoAxisHelicoid.PaperEveryOrientedAffineHeightSlabHasOneOriginalMaterialSampleOfComparablePositiveCurvatureAndWithSignedNormalTransverseToAnyIndependentlyPrescribedDirection
import TwoAxisHelicoid.PaperUniformDirectionalExcursionsOfPointedMinimalLimitsTransferToTheEntireOriginalSequenceInsideOneBoundedGeodesicParameterDisk
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold
open scoped Topology Manifold ContDiff RealInnerProductSpace
/-- At any height and any positive thickness the whole ordinary curvature-zoom sequence
retains original material points with both curvature and signed normal component bounded
away from zero. Both bounds and the spatial window work simultaneously for all height
directions and all independently specified normal test directions. -/
theorem each_material_sequence_at_a_nonzero_singularity_has_one_genuine_blowup_whose_every_prescribed_affine_slab_has_original_points_of_comparable_curvature_and_uniform_signed_gauss_transversality
    (s:PaperSurface){M:Set E3}(hs:s.image=M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S){a:ℕ→ℝ}(ap:∀i,0<a i)(shr:Tendsto a atTop (𝓝 0))(z:E3)(nz:z≠0)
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
      ∀H:ℝ,∀ε>0,∃K:ℕ,∀ᶠ i in atTop,∀n:E3,‖n‖=1→∀m:E3,‖m‖=1→∃v:s.carrier,
        ‖Z i v‖<(K:ℝ) ∧ |inner ℝ (Z i v) n-H|<ε ∧ 1<((K:ℝ)+1)*|inner ℝ (N (X v)) m| ∧
        1<((K:ℝ)+1)*surfaceCurvatureScale (Y i) v:=by
  intro X
  obtain ⟨ι,q,b,it,qz,short,grow,uc,cur,all⟩:=the_complete_pointed_minimal_plane_from_every_material_sequence_at_any_nonzero_original_singularity_has_a_dense_signed_gauss_image_realized_by_comparable_original_curvature_cores s hs normal hS ap shr z nz sing p hit
  refine ⟨ι,q,b,it,qz,short,grow,?_⟩
  intro Y Z
  have bp(i:ℕ):0<b i:=(uc i).1
  have cap:=all_material_in_each_bounded_window_of_a_raw_pointed_unit_curvature_zoom_at_a_nonzero_spatial_singularity_has_bounded_geodesic_parameters s (a ∘ ι) b (fun j=>ap _) bp (shr.comp it) grow q nz qz (fun j=>(uc j).2) cur
  have raw(i:ℕ)(w:s.carrier):surfaceCurvatureScale (fun v=>b i • s.position v) w=surfaceCurvatureScale (Y i) w:=by
    change _=surfaceCurvatureScale (fun v=>b i • (s.position v-s.position (q i))) w
    rw [positive_surface_dilation_curvature s.regular_charts s.minimal (bp i) (s.position (q i))]
    simpa only [sub_zero] using positive_surface_dilation_curvature s.regular_charts s.minimal (bp i) 0 w
  refine ⟨uc,cur,?_⟩
  intro H ε ep
  let P:=fun i (K:ℕ)=>∀n:E3,‖n‖=1→∀m:E3,‖m‖=1→∃v:s.carrier,
    ‖Z i v‖<(K:ℝ) ∧ |inner ℝ (Z i v) n-H|<ε ∧ 1<((K:ℝ)+1)*|inner ℝ (N (X v)) m| ∧ 1<((K:ℝ)+1)*surfaceCurvatureScale (Y i) v
  apply an_increasing_family_of_windows_eventually_sufficient_at_each_free_ultrafilter_is_sufficient_on_the_whole_sequence P
  · intro i j k le ok n un m um
    obtain ⟨v,sz,hi,norm,cc⟩:=ok n un m um
    have jk:(j:ℝ)≤(k:ℝ):=by exact_mod_cast le
    exact ⟨v,sz.trans_le jk,hi,norm.trans_le (mul_le_mul_of_nonneg_right (add_le_add_left jk 1) (abs_nonneg _)),cc.trans_le (mul_le_mul_of_nonneg_right (add_le_add_left jk 1) (surfaceCurvatureScale_nonnegative _ _))⟩
  · intro l finer
    obtain ⟨F,ν,⟨A⟩,emb,support,base,limit,side,field,desc,_,sphere⟩:=all l finer
    have dense(m:E3)(un:‖m‖=1)(e:ℝ)(pos:0<e):∃x∈range F,dist (ν x) m<e:=by
      obtain ⟨_,_,_,_,cap⟩:=sphere e pos
      obtain ⟨x,hx,_,angle,_⟩:=cap m un
      exact ⟨x,hx,angle⟩
    have ct:=fun R rp=>(cur R rp).filter_mono finer
    have path:=every_small_spatial_chord_on_the_actual_original_material_has_a_uniform_short_material_path_when_the_entire_pointed_limit_is_embedded s q b bp F emb.continuous emb.injective limit ct (fun R rp=>by obtain ⟨C,cp,h⟩:=cap R rp;exact ⟨C,cp,h.filter_mono finer⟩)
    obtain ⟨nc,unit,orth⟩:=original_geometric_normal_in_physical_chart s hs normal
    have graph:=every_material_point_of_a_bounded_pointed_window_has_a_single_actual_tangent_graph_covering_the_entire_uniform_spatial_subball s q b bp (N ∘ X) nc unit orth ct path
    have tube:=the_whole_curvature_normalized_original_surface_has_uniform_reach_and_normal_chord_control_on_each_uniformly_single_sheeted_window s q b bp (N ∘ X) unit graph
    obtain ⟨K,res⟩:=A.uniform_simultaneous_original_curvature_and_signed_gauss_transversality_in_every_prescribed_affine_height_slab bp emb.isProperMap base side limit field dense (N ∘ X) desc (fun T tp=>by obtain ⟨d,dp,h⟩:=tube T tp;exact ⟨d,dp,h.mono fun _ w=>w.2⟩) H ε ep
    refine ⟨K,?_⟩
    filter_upwards [res] with i ok n un m um
    obtain ⟨v,sz,hi,ga,cc⟩:=ok n un m um
    exact ⟨v,sz,hi,ga,(raw i v) ▸ cc⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.each_material_sequence_at_a_nonzero_singularity_has_one_genuine_blowup_whose_every_prescribed_affine_slab_has_original_points_of_comparable_curvature_and_uniform_signed_gauss_transversality
