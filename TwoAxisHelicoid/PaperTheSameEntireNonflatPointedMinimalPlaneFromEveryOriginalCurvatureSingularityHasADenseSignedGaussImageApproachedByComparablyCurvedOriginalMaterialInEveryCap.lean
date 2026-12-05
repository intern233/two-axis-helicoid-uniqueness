import TwoAxisHelicoid.PaperComparableOriginalCurvatureSeedsOnTheSamePointedEmbeddedPlaneMeetEveryPrescribedSignedGaussCapWithinInverseCurvatureDistanceOfThatSpatialPoint
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold
open scoped Topology Manifold ContDiff RealInnerProductSpace

/-- Every original material sequence at a nonzero genuine singularity produces one exact
curvature zoom. Each whole pointed immersed limit is a properly embedded plane, and the
prescribed signed original normal descends to its geometric normal. Every oriented cap
contains actual limiting normals of comparably curved samples in a bounded spatial disk. -/
theorem the_complete_pointed_minimal_plane_from_every_material_sequence_at_any_nonzero_original_singularity_has_a_dense_signed_gauss_image_realized_by_comparable_original_curvature_cores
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
      ∀l:Ultrafilter ℕ,(l:Filter ℕ)≤atTop→∃(F:ℂ→E3)(ν:E3→E3),Nonempty (CenteredOriginalPlaneCharts s q b l F) ∧
        Topology.IsClosedEmbedding F ∧ range F=materialSetTrace l (fun j=>range (Z j)) ∧ F 0=0 ∧
        TendstoLocallyUniformly (fun j=>s.pointedPhysicalExponential (q j) (b j)) F (l:Filter ℕ) ∧
        (∀m:E3,‖m‖=1→∀r>0,∃v:ℂ,‖F v‖<r ∧ 0 < inner ℝ (F v) m) ∧
        IsGeometricUnitNormalField (range F) ν ∧
        (∀x∈range F,∀w:ℕ→s.carrier,Tendsto (fun i=>Z i (w i)) (l:Filter ℕ) (𝓝 x) →
          Tendsto (fun i=>N (X (w i))) (l:Filter ℕ) (𝓝 (ν x))) ∧
        (∀T>0,∃δ>0,∀x∈range F,∀y∈range F,‖x‖<T → dist y x<δ →
          dist (ν y) (ν x)≤8*dist y x ∧ |inner ℝ (y-x) (ν x)|≤16*dist y x^2) ∧
        ∀ε>0,∃C>0,∃c>0,∀n:E3,‖n‖=1 → ∃y∈range F,‖y‖≤C ∧ dist (ν y) n<ε ∧
          ∃v:ℕ→s.carrier,Tendsto (fun i=>Z i (v i)) (l:Filter ℕ) (𝓝 y) ∧
            ∀ᶠ i in (l:Filter ℕ),c<surfaceCurvatureScale (Y i) (v i) ∧ HasShortPhysicalPath (fun w=>b i • X w) (q i) (v i) C:=by
  intro X
  obtain ⟨ι,q,b,it,qz,short,grow,uc,cur,paths,all⟩:=every_original_material_sequence_at_any_nonzero_curvature_singularity_has_a_single_pointed_blowup_with_uniform_small_chord_paths_for_every_original_pair_in_every_fixed_spatial_window s ap shr z nz sing p hit
  refine ⟨ι,q,b,it,qz,short,grow,?_⟩
  intro Y Z
  refine ⟨uc,cur,?_⟩
  intro l finer
  obtain ⟨F,charts,emb,support,zero,limit,side⟩:=all l finer
  have bp(i:ℕ):0<b i:=(uc i).1
  obtain ⟨nc,un,orth⟩:=original_geometric_normal_in_physical_chart s hs normal
  obtain ⟨ν,norm,desc,est⟩:=every_raw_pointed_geodesic_plane_with_strong_local_chord_arc_inherits_the_actual_prescribed_signed_geometric_unit_normal_of_its_entire_spatial_image s q b bp l (N ∘ X) nc un orth F limit (fun R rp=>(cur R rp).filter_mono finer) (fun R rp=>by obtain ⟨d,dp,h⟩:=paths R rp;exact ⟨d,dp,h.filter_mono finer⟩)
  refine ⟨F,ν,charts,emb,support,zero,limit,side,norm,desc,est,?_⟩
  have far:=a_raw_curvature_zoom_about_a_nonzero_original_spatial_mark_eventually_has_arbitrary_room_beyond_every_rescaled_fixed_core s (a ∘ ι) b (fun i=>ap _) bp (shr.comp it) grow q nz qz
  have cores:=every_signed_gauss_cap_on_a_pointed_plane_is_represented_with_comparably_curved_original_samples_within_a_uniform_inverse_curvature_distance_of_any_seed s hs normal hS q b bp l (range F) ν (fun A J=>(far A J).filter_mono finer) support desc
  have curvature(i:ℕ)(w:s.carrier):surfaceCurvatureScale (fun v=>b i • s.position v) w=surfaceCurvatureScale (Y i) w:=by
    change _=surfaceCurvatureScale (fun v=>b i • (s.position v-s.position (q i))) w
    rw [positive_surface_dilation_curvature s.regular_charts s.minimal (bp i) (s.position (q i))]
    simpa only [sub_zero] using positive_surface_dilation_curvature s.regular_charts s.minimal (bp i) 0 w
  intro ε ep
  obtain ⟨C,cp,c,sp,get⟩:=cores ε ep
  refine ⟨C,cp,c,sp,?_⟩
  have center:Tendsto (fun i=>Z i (q i)) (l:Filter ℕ) (𝓝 (0:E3)):=by simpa only [Z,sub_self,smul_zero] using (tendsto_const_nhds:Tendsto (fun _:ℕ=>(0:E3)) (l:Filter ℕ) (𝓝 0))
  intro n nn
  obtain ⟨y,iy,dist',cap,v,cv,core⟩:=get 0 q 1 zero_lt_one center (Eventually.of_forall fun i=>((curvature i (q i)).trans (uc i).2).ge) n nn
  exact ⟨y,iy,by simpa only [dist_zero_right,div_one] using dist',cap,v,cv,core.mono fun i h=>by simpa only [curvature,mul_one,div_one] using h⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_complete_pointed_minimal_plane_from_every_material_sequence_at_any_nonzero_original_singularity_has_a_dense_signed_gauss_image_realized_by_comparable_original_curvature_cores
