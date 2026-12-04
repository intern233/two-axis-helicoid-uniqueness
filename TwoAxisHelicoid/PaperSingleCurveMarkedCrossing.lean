import TwoAxisHelicoid.PaperOppositeResolutionPreservesHomology
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Function CategoryTheory
open scoped Topology ContDiff Manifold
variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

private def emptySpectatorMap (Y:Type) [TopologicalSpace Y] : C(Empty,Y) :=
  ⟨Empty.elim,continuous_of_discreteTopology⟩

omit [T2Space Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y] in
private theorem emptySpectatorParams {X:Type} (u:X→Y) :
    SpinFiberParam u (Sum.elim (⇑(emptySpectatorMap Y)) u) :=
  ⟨(Equiv.emptySum Empty X).symm,fun _=>rfl⟩

theorem single_curve_marked_crossing_erase (u:RegularSpinCurve Y)
    (good:GoodOrdinarySpinFamily (spinSingletonFamily u)) (s:ℝ) (hs:s∈Ioo (0:ℝ) 1)
    (hit:circleRealParameter u.map 0=circleRealParameter u.map s) :
    ∃ w:RegularSpinCurve Y,GoodOrdinarySpinFamily (spinSingletonFamily w) ∧
      geometricCircleHomologyClass w.map=geometricCircleHomologyClass u.map ∧
      (spinCurveMultipleImage w.map).ncard+1=(spinCurveMultipleImage u.map).ncard :=by
  let f:=circleRealParameter u.map
  let g:=fun t:ℝ=>f (s-t)
  let c:=chartAt ℂ (f 0)
  let D:=emptySpectatorMap Y
  let A:=spinSumMap D u.map
  have hu:ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ f:=good.smooth ()
  have hv:ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ g:=
    hu.comp ((contDiff_const.sub contDiff_id:ContDiff ℝ ∞ (fun t:ℝ=>s-t)).contMDiff)
  have z0:(0:ℝ)∈Ico (0:ℝ) (0+1):=by norm_num
  have s0:s∈Ico (0:ℝ) (0+1):=⟨hs.1.le,by linarith [hs.2]⟩
  have nh:((0:ℝ):OrientationCircle)≠(s:OrientationCircle):=
    fun h=>hs.1.ne ((AddCircle.coe_eq_coe_iff_of_mem_Ico (p:=(1:ℝ)) z0 s0).mp h)
  have orig:=spinSingletonFamily_params u
  have oldP:SpinFiberParam (spinFamilyMap (spinSingletonFamily u)) A:=orig.trans (emptySpectatorParams u.map)
  have none:∀x y z,spinNoTripleAt A x y z:=oldP.symm.noTriple good.ordinary
  have no:∀x y z,spinNoTripleAt (⇑u.map) x y z:=orig.symm.noTriple good.ordinary
  have cr:u.map (spinCircleParameter 0)=u.map (surgeryReverseMark s 0):=by
    change f 0=f (s-0)
    rwa [sub_zero]
  have diff:spinCircleParameter 0≠surgeryReverseMark s 0:=by
    change ((0:ℝ):OrientationCircle)≠((s-0:ℝ):OrientationCircle)
    simpa only [sub_zero] using nh
  have fiber:=spin_fiber_two_of_no_triple no diff cr
  have tr:crossingDeterminant (deriv (c ∘ f) 0) (deriv (c ∘ g) 0)≠0:=by
    have old:=good.transverse () () 0 s (fun e=>nh (congrArg (fun x:SpinFamilyDomain Unit=>x.2) e)) hit
    change crossingDeterminant (deriv (c ∘ f) 0) (deriv (fun t=>(c ∘ f) (s-t)) 0)≠0
    rw [deriv_comp_const_sub,sub_zero]
    change crossingDeterminant (deriv (c ∘ f) 0) (deriv (c ∘ f) s)≠0 at old
    intro h
    apply old
    simp only [crossingDeterminant,Complex.neg_re,Complex.neg_im] at h ⊢
    linarith
  have op:IsOpenMap spinCircleParameter:=QuotientAddGroup.isOpenMap_coe
  have op₂:IsOpenMap (surgeryReverseMark s):=by
    change IsOpenMap (fun t:ℝ=>((s-t:ℝ):OrientationCircle))
    simpa only [sub_eq_add_neg,Function.comp_def,spinCircleParameter] using op.comp ((isOpenMap_add_left s).comp (isOpenMap_neg ℝ))
  obtain ⟨U,uz,_,⟨e⟩⟩:=surface_disk_neighborhood (⊤:TopologicalSpace.Opens Y) (f 0) (by trivial)
  let _ : ContractibleSpace U:=e.contractibleSpace
  have simple:IsSimplyConnected (U:Set Y):=inferInstanceAs (SimplyConnectedSpace U)
  have loc₁:f ⁻¹' (U:Set Y)∈𝓝 (0:ℝ):=f.continuous.continuousAt (U.isOpen.mem_nhds uz)
  have loc₂: (fun t:ℝ=>f (s+t)) ⁻¹' (U:Set Y)∈𝓝 (0:ℝ):=by
    apply (f.continuous.comp (continuous_const.add continuous_id)).continuousAt
    change (U:Set Y)∈𝓝 (f (s+0))
    rw [add_zero,←hit]
    exact U.isOpen.mem_nhds uz
  obtain ⟨ε,ep,localCut⟩:=Metric.mem_nhds_iff.mp (inter_mem loc₁ loc₂)
  let bound:=min (ε/3) (min s (1-s)/8)
  have bp:0<bound:=lt_min (by positivity) (div_pos (lt_min hs.1 (by linarith [hs.2])) (by norm_num))
  have finite:(spinCurveMultipleImage A).Finite:=oldP.multipleImage ▸ good.finite
  obtain ⟨N,R,_,sub,cut,erase,count,_,clean,trace⟩:=compact_spectator_resolution_preserves_trace_germs u.map D
    spinCircleParameter (surgeryReverseMark s) (fun _ _=>(op _ isOpen_Ioo).union (op₂ _ isOpen_Ioo))
    hu hv cr diff fiber (fun z=>z.elim) finite none U uz bound bp tr
  have se:=cut.trans_le (min_le_left _ _)
  have sd:=cut.trans_le (min_le_right _ _)
  have sm₁:8*R.scale<s:=by linarith [min_le_left s (1-s)]
  have sm₂:8*R.scale<1-s:=by linarith [min_le_right s (1-s)]
  have old (t:ℝ) (ht:t∈Icc (-2*R.scale) (2*R.scale)) : f t∈U ∧ f (s+t)∈U :=by
    apply localCut
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt]
    constructor <;> linarith [ht.1,ht.2]
  obtain ⟨w,sw,p,j,q,k⟩:=single_curve_opposite_resolution R
    (fun t=>⟨hu t,u.regular t⟩) (circleRealParameter_periodic u.map) sm₁ sm₂
  have visit:SingleCurveResolutionVisits u.map w.map R:=⟨p,j,q,k⟩
  have pp:=single_curve_resolution_fiber_parameters u.map w.map R sm₁ sm₂ visit
  have param:=spinFiberParam_with_spectators (⇑u.map) (⇑D) spinCircleParameter (surgeryReverseMark s) R.scale R.first R.second (⇑w.map) pp
  have epw:SpinFiberParam (⇑w.map) _ := (emptySpectatorParams w.map).trans param
  have wpar:=(spinSingletonFamily_params w).trans epw
  refine ⟨w,good.after_surgery (fun _=>sw) oldP wpar (f 0) erase clean trace,?_,?_⟩
  · apply single_curve_opposite_resolution_homology u.map w.map (R.enlarge (show (N:Set Y)⊆U from sub)) simple sm₁ sm₂
      (fun t h=>(old t h).1) (fun t h=>(old t h).2) visit
  · rw [epw.multipleImage,(emptySpectatorParams u.map).multipleImage]
    exact count
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.single_curve_marked_crossing_erase
