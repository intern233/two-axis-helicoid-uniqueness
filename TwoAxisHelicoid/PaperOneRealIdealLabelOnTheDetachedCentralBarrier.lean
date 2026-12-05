import TwoAxisHelicoid.PaperSmoothSlopeOfActualDetachedCentralMaterialSection
import TwoAxisHelicoid.PaperAllDetachedBoundedSlopeGraphsKeepOneIdealLabel
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- All inner portions of the actual detached central barriers have one
ideal angle, uniformly and including their centers. The carrier may
have a raw singularity at the ambient limit of those centers. -/
theorem detached_central_material_barriers_have_uniformly_one_round_end_angle
    (s:PaperSurface){M:Set E3}(hs:s.image=M)(j:s.carrier≃ₜM)
    (jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    {N:E3→E3}(normal:IsGeometricUnitNormalField M N){S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S)
    (d:OpenPartialHomeomorph M ℂ)(hd:letI:=S;d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)
    (compact:IsCompact d.sourceᶜ){r R:ℝ}(rp:0<r)(target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R})
    (lim:Tendsto (fun p:M=>‖d p‖) (cocompact M) (𝓝 r))(core:s.carrier)
    {ι:Type*}{l:Filter ι}(a:ι→ℝ)(ap:∀i,0<a i)(shr:Tendsto a l (𝓝 0)){A η:ℝ}(large:0<A)(ep:0<η):
    let X:=coordinateToEuclidean ∘ s.position
    ∀ᶠ i in l,∀T δ:ℝ,0<T→δ≤1/4→∀D:DetachedFlatMaterialDisk (fun w=>a i • X w) (N ∘ X) core A T δ,
      ∀u∈closedBall (0:E3) (T/4),inner ℝ u (N (X D.p))=0→
      ∀v∈closedBall (0:E3) (T/4),inner ℝ v (N (X D.p))=0→
      dist (d (j (D.chart u))) (d (j (D.chart v)))<η:=by
  intro X
  let _:=S
  let _ : LocallyConnectedSpace M:=ChartedSpace.locallyConnectedSpace ℂ _
  let _:=punctured_torus_is_path_connected s.modelTorus
  let _ : PathConnectedSpace s.carrier:=s.topologicalType.symm.pathConnectedSpace
  let _ : PathConnectedSpace M:=j.pathConnectedSpace
  have norm':IsGeometricUnitNormalField s.image N:=hs ▸ normal
  have all:=every_original_graph_in_detached_components_retains_one_ideal_angle s hs j (j core) jp normal hS d hd compact rp target lim ap shr large ep
  filter_upwards [all] with i rule T δ tp small D u hu ou v hv ov
  let m:=N (X D.p)
  have un:‖m‖=1:=norm'.unit _ ⟨_,rfl⟩
  let E:=normalReferencePlaneCoordinates un
  let inc:=concentrationPlaneInclusion un
  let f:ℂ→M:=fun z=>j (D.chart (inc z))
  have Ieq(z:ℂ):inc z=(E z:E3):=rfl
  have fit(z:ℂ)(hz:z∈ball 0 T):inc z∈ball 0 T:=mem_ball_zero_iff.mpr ((E.norm_map z).trans_lt (mem_ball_zero_iff.mp hz))
  have ort(z:ℂ):inner ℝ (inc z) m=0:=(normalReferencePlane_mem _ _).mp (E z).property
  have fc:ContinuousOn f (ball 0 T):=j.continuous.comp_continuousOn (D.continuous.comp inc.continuous.continuousOn fit)
  obtain ⟨h,sm,graph⟩:=D.smooth_graph_with_bounded_slope s norm' (ap i) small un
  have detached(z:ℂ)(hz:z∈ball 0 T):f z∉connectedComponentIn ((fun w:M=>a i • (w:E3)) ⁻¹' ball 0 A) (j core):=by
    intro reached
    let W:=((fun w:M=>a i • (w:E3)) ⁻¹' ball 0 A)
    have incW:j.symm '' W⊆((fun w=>a i • X w) ⁻¹' ball 0 A):=by
      rintro _ ⟨w,hw,rfl⟩
      have eq:X (j.symm w)=(w:E3):=(jp (j.symm w)).symm.trans (congrArg Subtype.val (j.apply_symm_apply w))
      change a i • X (j.symm w)∈ball 0 A
      rw [eq];exact hw
    have inside:j core∈W:=connectedComponentIn_nonempty_iff.mp ⟨_,reached⟩
    have back:=j.symm.continuous.continuousOn.mapsTo_connectedComponentIn inside reached
    have got:=connectedComponentIn_mono (j.symm (j core)) incW back
    have eq:j.symm (f z)=D.chart (inc z):=j.symm_apply_apply _
    rw [eq,j.symm_apply_apply] at got
    exact (D.graph _ (fit z hz) (ort z)).1 got
  have hc:=rule T tp f h (a i • X D.p) m un fc sm (fun z hz=>⟨(graph z hz).1,detached z hz,by
    change a i • (j (D.chart (inc z)):E3)=_
    rw [jp];exact (graph z hz).2⟩)
  let U:=E.symm ⟨u,(normalReferencePlane_mem _ _).mpr ou⟩
  let V:=E.symm ⟨v,(normalReferencePlane_mem _ _).mpr ov⟩
  have ueq:inc U=u:=by rw [Ieq];exact congrArg Subtype.val (E.apply_symm_apply _)
  have veq:inc V=v:=by rw [Ieq];exact congrArg Subtype.val (E.apply_symm_apply _)
  have uin:U∈closedBall (0:ℂ) (T/4):=mem_closedBall_zero_iff.mpr ((E.symm.norm_map _).trans_le (mem_closedBall_zero_iff.mp hu))
  have vin:V∈closedBall (0:ℂ) (T/4):=mem_closedBall_zero_iff.mpr ((E.symm.norm_map _).trans_le (mem_closedBall_zero_iff.mp hv))
  have equal:=hc U uin V vin
  change dist (d (j (D.chart (inc U)))) (d (j (D.chart (inc V))))<η at equal
  rwa [ueq,veq] at equal
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.detached_central_material_barriers_have_uniformly_one_round_end_angle

