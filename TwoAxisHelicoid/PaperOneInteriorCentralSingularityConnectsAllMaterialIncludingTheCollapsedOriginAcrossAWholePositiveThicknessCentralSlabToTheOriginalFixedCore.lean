import TwoAxisHelicoid.PaperOneInteriorCentralCurvatureSingularityForcesAllOriginalSheetsNearEveryCompactPartOfThePuncturedCentralDiskIntoTheSameCoreComponent
import TwoAxisHelicoid.PaperEveryOriginalMaterialPointOutsideTheFixedCoreComponentHasItsOwnConnectedPhysicalHeightArmToTheObservationSphereAtEveryLargeScale
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- Positive physical thickness is available on the complete smaller central disk.
A detached point would bring its own level arm to a captured equatorial circle. -/
theorem one_nonzero_central_singularity_makes_all_material_over_a_positive_thickness_slab_of_every_smaller_central_disk_accessible_to_the_fixed_core
    (s:PaperSurface)(core:s.carrier)
    {a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(sh:Tendsto a atTop (𝓝 0)){S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃q:s.carrier,a i • coordinateToEuclidean (s.position q)∈V ∧
      B<surfaceCurvatureScale (fun p=>a i • s.position p) q)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀q:s.carrier,a i • coordinateToEuclidean (s.position q)∈V→
      surfaceCurvatureScale (fun p=>a i • s.position p) q≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃q:s.carrier,a i • coordinateToEuclidean (s.position q)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀q:s.carrier,a i • coordinateToEuclidean (s.position q)∉V)
    {m:E3}(flat:IsFlatBlowdownPlane A m 0){b:ℝ}{z:E3}(zs:z∈S)(zn:z≠0)(zp:inner ℝ z m=0)(zb:‖z‖<b)
    {t:ℝ}(tp:0≤t)(tb:t<b):
    let Y:=fun (i:ℕ)(q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    ∃η>0,∀ᶠ i in (l:Filter ℕ),∀q:s.carrier,‖Y i q‖≤t→|inner ℝ (Y i q) m|<η →
      q∈connectedComponentIn ((Y i) ⁻¹' ball 0 b) core:=by
  intro Y
  let R:=(t+b)/2
  have tr:t<R:=by dsimp [R];linarith
  have rb:R<b:=by dsimp [R];linarith
  have rp:0<R:=tp.trans_lt tr
  have bp:=rp.trans rb
  let h:=fun v:E3=>inner ℝ v m
  have ch:Continuous h:=continuous_id.inner continuous_const
  let K:=sphere (0:E3) R ∩ h ⁻¹' {(0:ℝ)}
  have ck:IsCompact K:=(isCompact_sphere 0 R).inter_right (isClosed_singleton.preimage ch)
  have normx(x:E3)(xs:x∈sphere 0 R):‖x‖=R:=by simpa [mem_sphere,dist_zero_right] using xs
  obtain ⟨O,op,kO,capture⟩:=one_nonzero_central_singularity_captures_every_original_sheet_near_each_compact_part_of_the_punctured_central_disk_into_the_same_core_component
    s core finer sh A blow regular hits outside flat zs zn zp zb ck (by
      intro x hx
      have eq:=normx x hx.1
      exact ⟨norm_ne_zero_iff.mp (eq.trans_ne rp.ne'),hx.2,eq.trans_lt rb⟩)
  let B:=sphere (0:E3) R ∩ Oᶜ
  have cb:IsCompact B:=(isCompact_sphere 0 R).inter_right op.isClosed_compl
  have avoid:(0:ℝ)∉h '' B:=by
    rintro ⟨x,hx,level⟩;exact hx.2 (kO ⟨hx.1,level⟩)
  have near:(h '' B)ᶜ∈𝓝 (0:ℝ):=(cb.image ch).isClosed.isOpen_compl.mem_nhds avoid
  obtain ⟨η,ηp,clear⟩:=Metric.mem_nhds_iff.mp near
  let F:HelicoidSpatialFrame:=⟨referencePlaneFrameMap flat.1,referencePlaneFrameMap_orthogonal flat.1,0⟩
  have level(x:E3):blowdownFrameLinearHeight F x=h x:=by
    change referencePlaneFrameMap flat.1 (surfaceCartesianEquiv x) 2=_
    rw [referencePlaneFrameMap_apply,surfaceEuclidean_toCartesian];exact real_inner_comm _ _
  obtain arms:=at_every_large_physical_scale_every_detached_material_point_has_a_connected_height_arm_to_the_observation_sphere_staying_outside_the_core_component (s:=s) (core:=core) A.positive sh bp
  refine ⟨η,ηp,?_⟩
  filter_upwards [capture,finer arms] with i cap arm
  intro q small low
  by_contra detached
  obtain ⟨Q,con,root,ctrl,w,wQ,edge⟩:=arm q (mem_ball_zero_iff.mpr (small.trans_lt tb)) detached F
  have ct:Continuous (Y i):=(continuous_const (y:=a i)).smul (coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous)
  obtain ⟨v,vQ,vr⟩:=con.intermediate_value root wQ ct.norm.continuousOn (show R∈Icc ‖Y i q‖ ‖Y i w‖ from ⟨small.trans tr.le,rb.le.trans_eq edge.symm⟩)
  have onS:Y i v∈sphere 0 R:=by simpa only [mem_sphere,dist_zero_right] using vr
  have ht:h (Y i v)=h (Y i q):=(level _).symm.trans ((ctrl v vQ).2.2.2.trans (level _))
  have hv: h (Y i v)∈ball 0 η:=mem_ball_zero_iff.mpr (by simpa only [ht,Real.norm_eq_abs] using low)
  have within:Y i v∈O:=by by_contra bad;exact (clear hv) ⟨Y i v,⟨onS,bad⟩,rfl⟩
  exact (ctrl v vQ).2.1 (cap v within)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.one_nonzero_central_singularity_makes_all_material_over_a_positive_thickness_slab_of_every_smaller_central_disk_accessible_to_the_fixed_core
