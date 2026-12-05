import TwoAxisHelicoid.PaperPhysicalPathCrossesMaterialGraph
import TwoAxisHelicoid.PaperEveryIsometricComplexProjectionIsLocallyInjectiveOnTheTransverseOriginalSurface
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology unitInterval RealInnerProductSpace
/-- A path and a continuous material section over its projected path cannot
coincide even once if their starting points differ. Local injectivity is
needed only on the section. -/
theorem two_continuous_material_lifts_of_one_path_cannot_meet_once_after_distinct_starts
    {M E:Type*}[TopologicalSpace M][T2Space M](P:M→E){f g:unitInterval→M}
    (cf:Continuous f)(cg:Continuous g)(proj:∀t,P (f t)=P (g t))
    (inj:∀t,∃V∈𝓝 (g t),InjOn P V)(apart:f 0≠g 0):∀t,f t≠g t:=by
  intro t meet
  let K:={u:unitInterval|f u=g u}
  have closed:IsClosed K:=isClosed_eq cf cg
  have op:IsOpen K:=by
    rw [isOpen_iff_mem_nhds]
    intro u hu
    obtain ⟨V,near,one⟩:=inj u
    have nf:V∈𝓝 (f u):=by rwa [show f u=g u from hu]
    filter_upwards [cf.continuousAt.preimage_mem_nhds nf,cg.continuousAt.preimage_mem_nhds near] with w a b
    exact one a b (proj w)
  have entire:K=univ:=IsClopen.eq_univ ⟨closed,op⟩ ⟨t,meet⟩
  exact apart (show (0:unitInterval)∈K from entire ▸ mem_univ _)

/-- Original high-side points cannot be joined to low-side points in a
bounded window covered by a transverse material section. The assertion
allows arbitrary other sheets in the window. -/
theorem a_true_transverse_material_graph_forbids_every_path_crossing_between_its_two_height_sides_inside_its_projection_disk
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    {m:E3}(unit:‖m‖=1){a:ℝ}(ap:0<a){B:ℝ}
    (F:C(closedBall (0:ℂ) B,s.carrier))
    (proj:∀z,concentrationPlaneProjection unit (a • coordinateToEuclidean (s.position (F z)))=z.val)
    (tr:∀z,inner ℝ m (N (coordinateToEuclidean (s.position (F z))))≠0)
    {s0 s1:ℝ}(band:∀z,inner ℝ (a • coordinateToEuclidean (s.position (F z))) m∈Ioo s0 s1)
    {p q:s.carrier}(γ:Path p q)(start:inner ℝ (a • coordinateToEuclidean (s.position p)) m≤ s0)
    (finish:s1≤ inner ℝ (a • coordinateToEuclidean (s.position q)) m)
    (room:∀t:unitInterval,‖concentrationPlaneProjection unit (a • coordinateToEuclidean (s.position (γ t)))‖≤B):False:=by
  let X:=coordinateToEuclidean ∘ s.position
  let Y:=fun q:s.carrier=>a • X q
  let P:=concentrationPlaneProjection unit
  let v:=fun t:unitInterval=>(⟨P (Y (γ t)),mem_closedBall_zero_iff.mpr (room t)⟩:closedBall (0:ℂ) B)
  let G:=fun t:unitInterval=>F (v t)
  have yc:Continuous Y:=(coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous).const_smul a
  have vc:Continuous v:=(P.continuous.comp (yc.comp γ.continuous)).subtype_mk _
  have gc:Continuous G:=F.continuous.comp vc
  obtain ⟨nc,nu,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  have same(t:unitInterval):P (Y (γ t))=P (Y (G t)):=(proj (v t)).symm
  have localInj(t:unitInterval):∃V∈𝓝 (G t),InjOn (P ∘ Y) V:=by
    obtain ⟨_,loc⟩:=the_original_physical_projection_is_a_local_homeomorphism_everywhere_its_normal_is_transverse s (N ∘ X) nc nu orth unit
    obtain ⟨e,inside,agree⟩:=loc (G t) (tr (v t))
    refine ⟨e.source,e.open_source.mem_nhds inside,?_⟩
    intro u hu w hw eq
    apply e.injOn hu hw
    rw [←agree]
    change P (X u)=P (X w)
    change P (a • X u)=P (a • X w) at eq
    rw [map_smul,map_smul] at eq
    exact smul_right_injective ℂ ap.ne' eq
  have src:inner ℝ (Y (γ 0)) m< inner ℝ (Y (G 0)) m:=by rw [γ.source];exact start.trans_lt (band (v 0)).1
  have dst:inner ℝ (Y (G 1)) m< inner ℝ (Y (γ 1)) m:=by rw [γ.target];exact (band (v 1)).2.trans_le finish
  have different:=two_continuous_material_lifts_of_one_path_cannot_meet_once_after_distinct_starts (P ∘ Y) γ.continuous gc same localInj (fun eq=>src.ne (congrArg (fun p=>inner ℝ (Y p) m) eq))
  obtain ⟨t,height⟩:=intermediate_value_univ₂ ((yc.comp γ.continuous).inner continuous_const) ((yc.comp gc).inner continuous_const) src.le dst.le
  change inner ℝ (Y (γ t)) m=inner ℝ (Y (G t)) m at height
  have po:=same t
  have e0:P (Y (γ t)-Y (G t))=0:=by rw [map_sub,po,sub_self]
  have he:inner ℝ (Y (γ t)-Y (G t)) m=0:=by rw [inner_sub_left,height,sub_self]
  have formula(w:E3):concentrationPlaneInclusion unit (P w)=w-inner ℝ w m • m:=by
    change (((normalReferencePlaneCoordinates unit) ((normalReferencePlaneCoordinates unit).symm ((normalReferencePlane m).orthogonalProjectionOnto w)):normalReferencePlane m):E3)=_
    rw [LinearIsometryEquiv.apply_symm_apply,normalReferencePlane_projection unit,fixedNormalProjection_apply];rfl
  have split:=formula (Y (γ t)-Y (G t))
  rw [e0,map_zero,he,zero_smul,sub_zero] at split
  have eq:=sub_eq_zero.mp split.symm
  exact different t (s.closedEmbedding.injective (surfaceCartesianEquiv.symm.injective (smul_right_injective E3 ap.ne' eq)))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.two_continuous_material_lifts_of_one_path_cannot_meet_once_after_distinct_starts
#print axioms TwoAxisHelicoid.Paper.a_true_transverse_material_graph_forbids_every_path_crossing_between_its_two_height_sides_inside_its_projection_disk
