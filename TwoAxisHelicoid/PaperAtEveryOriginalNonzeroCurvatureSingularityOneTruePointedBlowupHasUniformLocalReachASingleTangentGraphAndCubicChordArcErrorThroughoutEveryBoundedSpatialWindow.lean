import TwoAxisHelicoid.PaperEveryBoundedSpatialWindowInASingleSheetedPointedCurvatureZoomHasUniformUniqueNearestProjectionAndControlledSignedOriginalNormals
import TwoAxisHelicoid.PaperTheTrueSpatialSpeedOnACurvatureBoundedTangentGraphDiffersFromUnitSpeedByAtMostAQuadraticFunctionOfTheProjectedRadius
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold
open scoped Topology Manifold ContDiff RealInnerProductSpace

/-- From every sequence of original samples at a nonzero true curvature singularity, one
marked curvature zoom controls all material in each bounded window by uniformly single
tangent graphs. The signed normal, nearest point and cubic short-path estimates hold
throughout the window on the ordinary sequence. -/
theorem every_nonzero_original_curvature_singularity_from_every_material_sequence_yields_uniform_single_graphs_unique_nearest_points_and_cubic_physical_chord_arc_error_on_one_genuine_blowup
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
      (∀l:Ultrafilter ℕ,(l:Filter ℕ)≤atTop→∃F:ℂ→E3,Nonempty (CenteredOriginalPlaneCharts s q b l F) ∧
        Topology.IsClosedEmbedding F ∧ range F=materialSetTrace l (fun j=>range (Z j)) ∧ F 0=0 ∧
        TendstoLocallyUniformly (fun j=>s.pointedPhysicalExponential (q j) (b j)) F (l:Filter ℕ) ∧
        ∀m:E3,‖m‖=1→∀r>0,∃v:ℂ,‖F v‖<r ∧ 0 < inner ℝ (F v) m) ∧
      ∃N:s.carrier→E3,Continuous N ∧ ∃unit:∀v,‖N v‖=1,
        (∀w v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ w).symm) ((chartAt ℂ w) w) v)) (N w)=0) ∧
        ∀T>0,∃τ>0,∀ᶠ i in atTop,
          (∀x:E3,‖x‖<T → (∃w:s.carrier,dist x (Z i w)<τ) →
            ∃!u:s.carrier,∀v:s.carrier,dist x (Z i u)≤dist x (Z i v)) ∧
          ∀u:s.carrier,‖Z i u‖<T → ∃G:UniformTangentGraph (fun w=>b i • s.position w) N u 2 (1/32),
            ∀w:s.carrier,dist (Z i w) (Z i u)<τ →
              let d:=dist (Z i w) (Z i u)
              (∃v∈ball (0:ℂ) (1/32),G.complexParameter (unit u) v=w ∧ ‖v‖≤d) ∧
              ‖N w-N u‖≤8*d ∧ HasShortPhysicalPath (Z i) u w (d+128*d^3):=by
  intro X
  obtain ⟨ι,q,b,it,qz,close,grow,unitCur,cur,paths,limits⟩:=every_original_material_sequence_at_any_nonzero_curvature_singularity_has_a_single_pointed_blowup_with_uniform_small_chord_paths_for_every_original_pair_in_every_fixed_spatial_window s ap shr z nz sing p hit
  refine ⟨ι,q,b,it,qz,close,grow,?_⟩
  intro Y Z
  have bp(j:ℕ):0<b j:=(unitCur j).1
  obtain ⟨N,nc,unit,orth⟩:=punctured_minimal_immersion_continuous_unit_normal s.topologicalType s.smooth s.immersion s.minimal
  have graph:=every_material_point_of_a_bounded_pointed_window_has_a_single_actual_tangent_graph_covering_the_entire_uniform_spatial_subball s q b bp N nc unit orth cur paths
  have tube:=the_whole_curvature_normalized_original_surface_has_uniform_reach_and_normal_chord_control_on_each_uniformly_single_sheeted_window s q b bp N unit graph
  refine ⟨unitCur,cur,limits,N,nc,unit,orth,?_⟩
  intro T tp
  obtain ⟨r,rp,g⟩:=graph T tp
  obtain ⟨τ,ep,t⟩:=tube T tp
  refine ⟨min τ r,lt_min ep rp,?_⟩
  let W:=fun i (u:s.carrier)=>b i • X u
  have eq(i:ℕ)(w v:s.carrier):dist (Z i w) (Z i v)=dist (W i w) (W i v):=by
    change dist (b i • (X w-X (q i))) (b i • (X v-X (q i)))=_
    rw [smul_sub,smul_sub,dist_sub_right]
  filter_upwards [g,t] with i charts h
  refine ⟨fun x hx near=>h.1 x hx (near.imp fun w hw=>hw.trans_le (min_le_left _ _)),?_⟩
  intro u hu
  obtain ⟨G,full⟩:=charts u hu
  refine ⟨G,?_⟩
  intro w small d
  obtain ⟨v,hv,ew,vn⟩:=full w ((eq i w u).symm.trans_lt (small.trans_le (min_le_right _ _)))
  refine ⟨⟨v,hv,ew,vn.trans_eq (eq i w u).symm⟩,h.2 u w hu (small.trans_le (min_le_left _ _)),?_⟩
  have path:=a_material_tangent_graph_joins_its_center_to_any_original_sample_with_physical_speed_at_most_chord_plus_one_hundred_twenty_eight_chord_cubed s (bp i) G (unit u) orth hv
  change HasShortPhysicalPath (W i) u (G.complexParameter (unit u) v) _ at path
  rw [ew] at path
  change HasShortPhysicalPath (W i) u w (dist (W i w) (W i u)+128*dist (W i w) (W i u)^3) at path
  have scale(k m:s.carrier):dist (Z i k) (Z i m)=1*dist (W i k) (W i m):=by rw [one_mul,eq]
  dsimp only [d]
  simpa only [one_mul,eq] using path.of_dist_scale zero_lt_one scale
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_nonzero_original_curvature_singularity_from_every_material_sequence_yields_uniform_single_graphs_unique_nearest_points_and_cubic_physical_chord_arc_error_on_one_genuine_blowup
