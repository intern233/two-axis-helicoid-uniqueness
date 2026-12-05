import TwoAxisHelicoid.PaperAnEmbeddedPointedGeodesicPlaneLimitControlsAllActualSmallMaterialChordsOnEachBoundedSpatialWindow
import TwoAxisHelicoid.PaperAUniformPositiveThresholdAlongEveryCofinalUltrafilterGivesASingleThresholdOnTheWholeSequence
import TwoAxisHelicoid.PaperEveryOriginalMaterialSequenceAtANonzeroGenuineSingularityProducesAProperlyEmbeddedNonflatWholePointedMinimalPlane
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold Bundle
open scoped Topology Manifold ContDiff RealInnerProductSpace ENNReal

/-- At every nonzero curvature singularity and from any prescribed approaching material
samples, one sequence of curvature-normalized blowups has uniform local chord-arc bounds on
every bounded spatial window. The paths and their speeds belong to the actual original surface. -/
theorem every_original_material_sequence_at_any_nonzero_curvature_singularity_has_a_single_pointed_blowup_with_uniform_small_chord_paths_for_every_original_pair_in_every_fixed_spatial_window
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
      (∀T>0,∃δ>0,∀ᶠ j in atTop,∀w v:s.carrier,‖Z j w‖<T → ‖Z j v‖<T → dist (Z j v) (Z j w)<δ →
        HasShortPhysicalPath (Z j) w v (80*dist (Z j v) (Z j w))) ∧
      ∀l:Ultrafilter ℕ,(l:Filter ℕ)≤atTop→∃F:ℂ→E3,Nonempty (CenteredOriginalPlaneCharts s q b l F) ∧
        Topology.IsClosedEmbedding F ∧ range F=materialSetTrace l (fun j=>range (Z j)) ∧ F 0=0 ∧
        TendstoLocallyUniformly (fun j=>s.pointedPhysicalExponential (q j) (b j)) F (l:Filter ℕ) ∧
        ∀m:E3,‖m‖=1→∀r>0,∃v:ℂ,‖F v‖<r ∧ 0 < inner ℝ (F v) m:=by
  intro X
  obtain ⟨ι,q,b,it,qz,short,grow,unit,cur,all⟩:=every_original_material_sequence_at_a_nonzero_genuine_singularity_produces_a_properly_embedded_entire_nonflat_pointed_minimal_plane s ap shr z nz sing p hit
  have bp(j:ℕ):0<b j:=(unit j).1
  have cap:=all_material_in_each_bounded_window_of_a_raw_pointed_unit_curvature_zoom_at_a_nonzero_spatial_singularity_has_bounded_geodesic_parameters s (a ∘ ι) b (fun j=>ap _) bp (shr.comp it) grow q nz qz (fun j=>(unit j).2) cur
  refine ⟨ι,q,b,it,qz,short,grow,?_⟩
  intro Y Z
  refine ⟨unit,cur,?_,?_⟩
  · intro T tp
    let P:=fun j (δ:ℝ)=>∀w v:s.carrier,‖Z j w‖<T → ‖Z j v‖<T → dist (Z j v) (Z j w)<δ →
      HasShortPhysicalPath (Z j) w v (80*dist (Z j v) (Z j w))
    apply a_decreasing_family_of_radius_tests_valid_at_positive_scale_along_each_cofinal_ultrafilter_is_eventually_valid_at_a_single_positive_scale P
    · intro j r t _ le ok w v hw hv h
      exact ok w v hw hv (h.trans_le le)
    · intro l finer
      obtain ⟨F,_,proper,emb,_,_,lim,_,_,_⟩:=all l finer
      apply every_small_spatial_chord_on_the_actual_original_material_has_a_uniform_short_material_path_when_the_entire_pointed_limit_is_embedded s q b bp F proper.continuous emb.injective lim (fun R rp=>(cur R rp).filter_mono finer) _ T tp
      intro R rp
      obtain ⟨C,cp,within⟩:=cap R rp
      exact ⟨C,cp,within.filter_mono finer⟩
  · intro l finer
    obtain ⟨F,A,_,emb,support,center,lim,_,_,cross⟩:=all l finer
    exact ⟨F,A,emb,support,center,lim,cross⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_original_material_sequence_at_any_nonzero_curvature_singularity_has_a_single_pointed_blowup_with_uniform_small_chord_paths_for_every_original_pair_in_every_fixed_spatial_window
