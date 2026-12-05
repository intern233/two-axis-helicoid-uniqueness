import TwoAxisHelicoid.PaperEveryRegularPointOfAFlatLevelHasControlledExactOriginalSheetsAcrossAnyCompactPlanarPieceInOnePhysicalWindow
import TwoAxisHelicoid.PaperCompactUltrafilterLimitsOfConnectedMaterialSets
import TwoAxisHelicoid.PaperOriginalNormalsFlattenUniformlyOnEachCompactPortionOfARegularFlatLevel

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace Manifold ContDiff

/-- An original material class that contains each connected piece of the observed
image it meets has relatively open trace on a regular flat plane inside the observation region.
Original points may approach the initial point from arbitrary nearby fibers. -/
theorem a_material_class_saturated_in_any_prescribed_open_observation_region_has_relatively_open_trace_at_each_regular_central_flat_point_in_that_region
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    {a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop){S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀q:s.carrier,a i • coordinateToEuclidean (s.position q)∈V→
      surfaceCurvatureScale (fun p=>a i • s.position p) q≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃q:s.carrier,a i • coordinateToEuclidean (s.position q)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀q:s.carrier,a i • coordinateToEuclidean (s.position q)∉V)
    {m:E3}(flat:IsFlatBlowdownPlane A m 0)(T:ℕ→Set E3){U₀:Set E3}(op₀:IsOpen U₀)
    (image:∀i,T i⊆range (fun q:s.carrier=>a i • coordinateToEuclidean (s.position q)))
    (saturated:∀i U,IsPreconnected U→U⊆U₀→U⊆range (fun q:s.carrier=>a i • coordinateToEuclidean (s.position q))→
      (U∩T i).Nonempty→U⊆T i)
    {x:E3}(trace:x∈materialSetTrace l T)(inside:x∈U₀)(plane:inner ℝ x m=0)(reg:x∉S):
    ∃t>0,∀y∈ball x t,inner ℝ y m=0→y∈materialSetTrace l T:=by
  obtain ⟨nc,unit,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  obtain ⟨O,op,xO,window⟩:=each_regular_point_of_a_flat_blowdown_plane_has_a_physical_window_carrying_uniform_true_graphs_from_any_seed_on_any_compact_planar_piece
    s _ nc unit orth finer A regular hits outside flat x plane reg
  obtain ⟨R,Rp,sub⟩:=Metric.mem_nhds_iff.mp (op.mem_nhds xO)
  obtain ⟨B,Bp,within⟩:=Metric.mem_nhds_iff.mp (op₀.mem_nhds inside)
  let t:=min (R/2) (B/4)
  have tp:0<t:=lt_min (half_pos Rp) (div_pos Bp (by norm_num))
  have tR:t<R:=(min_le_left _ _).trans_lt (half_lt_self Rp)
  have tB:t≤B/4:=min_le_right _ _
  let H:=normalReferencePlane m
  let K:=closedBall x t ∩ (H:Set E3)
  have ck:IsCompact K:=(isCompact_closedBall x t).inter_right H.closed_of_finiteDimensional
  have co:IsPreconnected K:=((convex_closedBall x t).inter H.convex).isPreconnected
  have kO:K⊆O:=fun _ h=>sub (closedBall_subset_ball tR h.1)
  have kP:∀z∈K,inner ℝ z m=0:=fun _ h=>(normalReferencePlane_mem _ _).mp h.2
  let π:=fun v:E3=>(H.orthogonalProjectionOnto v:E3)
  have cπ:Continuous π:=continuous_subtype_val.comp H.orthogonalProjectionOnto.continuous
  have dec(v:E3):π v+inner ℝ v m • m=v:=by
    change ((normalReferencePlane m).orthogonalProjectionOnto v:E3)+_=v
    rw [normalReferencePlane_projection flat.1,fixedNormalProjection_apply]
    exact sub_add_cancel _ _
  have px:π x=x:=by simpa [plane] using dec x
  refine ⟨t,tp,?_⟩
  intro y yr yP V nV
  obtain ⟨η,ηp,vsub⟩:=Metric.mem_nhds_iff.mp nV
  let ε:=min t η
  have ep:0<ε:=lt_min tp ηp
  obtain ⟨d,dp,graphs⟩:=window K ck kO kP ε ep
  have near:({v:E3|π v∈ball x t}∩{v:E3 | |inner ℝ v m|<d})∈𝓝 x:=by
    apply inter_mem
    · exact cπ.continuousAt.preimage_mem_nhds (by rw [px];exact ball_mem_nhds x tp)
    · exact (continuous_id.inner continuous_const).abs.continuousAt.eventually_lt_const (by simpa [plane] using dp)
  filter_upwards [graphs,trace _ near] with i graph hit
  obtain ⟨v,inT,proj,low⟩:=hit
  have init:π v∈K:=⟨ball_subset_closedBall proj,(H.orthogonalProjectionOnto v).property⟩
  obtain ⟨g,cg,start,lift⟩:=graph (π v) init (inner ℝ v m) low ((dec v).symm ▸ image i inT)
  let G:=fun z:E3=>z+g z • m
  have cg':ContinuousOn G K:=continuousOn_id.add (cg.smul continuousOn_const)
  have close(z)(hk:z∈K):dist (G z) z<ε:=by
    simpa [G,dist_eq_norm,norm_smul,flat.1] using (lift z hk).1
  have gb:G '' K⊆U₀:=by
    rintro _ ⟨z,hk,rfl⟩
    have dz:=dist_triangle (G z) z x
    have kt:dist z x≤t:=hk.1
    have gt:dist (G z) z<t:=(close z hk).trans_le (min_le_left _ _)
    apply within
    exact mem_ball.mpr (by linarith only [dz,kt,gt,tB,Bp])
  have sat:=saturated i (G '' K) (co.image G cg') gb (by rintro _ ⟨z,hk,rfl⟩;exact (lift z hk).2) (by
    refine ⟨v,⟨π v,init,?_⟩,inT⟩
    change π v+g (π v) • m=v
    rw [start,dec])
  have yK:y∈K:=⟨ball_subset_closedBall yr,(normalReferencePlane_mem _ _).mpr yP⟩
  exact ⟨G y,sat ⟨y,yK,rfl⟩,vsub ((close y yK).trans_le (min_le_right _ _))⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_material_class_saturated_in_any_prescribed_open_observation_region_has_relatively_open_trace_at_each_regular_central_flat_point_in_that_region

