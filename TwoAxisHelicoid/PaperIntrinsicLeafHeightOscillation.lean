import TwoAxisHelicoid.PaperAffineLeafHeightMinimum

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Topology Metric Manifold InnerProductSpace
open scoped Topology Manifold ContDiff RealInnerProductSpace

/-- A physical linear height on a connected regular leaf has no local
maximum unless it is constant, including at critical levels. -/
theorem BlowdownRegularAtlas.intrinsic_leaf_height_no_local_max {s:PaperSurface} {a:ℕ→ℝ}
    {l:Ultrafilter ℕ} {S L:Set E3} (A:BlowdownRegularAtlas s a l S L) {x:E3} (reg:x∈L\S)
    (H:E3→L[ℝ]ℝ) (varies:∃p q:IntrinsicBlowdownLeaf A x,H p.position≠H q.position)
    (p:IntrinsicBlowdownLeaf A x) :
    letI:=A.intrinsicLeafTopology reg
    ¬IsLocalMax (fun v:IntrinsicBlowdownLeaf A x=>H v.position) p:=by
  let _:=A.intrinsicLeafTopology reg
  let _:=A.intrinsicLeafChartedSpace reg
  let _:=A.intrinsicLeaf_pathConnected reg
  let h:=fun q:IntrinsicBlowdownLeaf A x=>H q.position
  have harm(q:IntrinsicBlowdownLeaf A x):HarmonicAt (h ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q):=by
    let e:=chartAt ℂ q
    have data:=(A.intrinsicLeaf_chart_geometry reg e (chart_mem_atlas ℂ q)).2
    have spatial:=(physical_geometry_of_harmonic_immersion_chart e data (e.map_source (mem_chart_source ℂ q))).1
    have eq:h ∘ e.symm=H ∘ (coordinateToEuclidean ∘ (IntrinsicBlowdownLeaf.cartesian A ∘ e.symm)):=by
      funext z
      exact congrArg H (surfaceEuclidean_toCartesian _).symm
    rw [show chartAt ℂ q=e from rfl,eq]
    exact spatial.comp_CLM H
  intro max
  let e:=chartAt ℂ p
  have ps:p∈e.source:=mem_chart_source ℂ p
  have eq:e.symm (e p)=p:=e.left_inv ps
  have cm:IsLocalMax (h ∘ e.symm) (e p):=by
    change ∀ᶠ z in 𝓝 (e p), h (e.symm z)≤h (e.symm (e p))
    rw [eq]
    have t:= (e.symm.continuousAt (e.map_source ps)).tendsto
    rw [eq] at t
    exact t.eventually max
  have loc:=harmonic_eventually_constant_at_local_max (harm p) cm
  have seed:(fun q=>h q-h p)=ᶠ[𝓝 p] 0:=by
    filter_upwards [e.open_source.mem_nhds ps,(e.continuousAt ps).eventually loc] with q qs he
    change h (e.symm (e q))=h (e.symm (e p)) at he
    rw [e.left_inv qs,eq] at he
    exact sub_eq_zero.mpr he
  have all:∀q,h q-h p=0:=analytic_equation_continues_in_local_charts (f:=fun q=>h q-h p)
    (fun q=>⟨chartAt ℂ q,mem_chart_source ℂ q,(_root_.HarmonicAt.analyticAt (harm q)).sub analyticAt_const⟩) seed
  obtain ⟨u,v,ne⟩:=varies
  exact ne ((sub_eq_zero.mp (all u)).trans (sub_eq_zero.mp (all v)).symm)

/-- On the actual preferred approximable patch of a nonconstant leaf,
both sides of its center height occur in every neighborhood of zero. -/
theorem BlowdownRegularAtlas.actual_patch_height_oscillates {s:PaperSurface} {a:ℕ→ℝ}
    {l:Ultrafilter ℕ} {S L:Set E3} (A:BlowdownRegularAtlas s a l S L) {x:E3} (reg:x∈L\S)
    (H:E3→L[ℝ]ℝ) (varies:∃p q:IntrinsicBlowdownLeaf A x,H p.position≠H q.position)
    (q:IntrinsicBlowdownLeaf A x):
    let Q:=A.patches q.position (A.leaf_subset_regular reg q.mem_leaf)
    let h:=H ∘ coordinateToEuclidean ∘ Q.position
    (¬IsLocalMax h 0) ∧ (¬IsLocalMin h 0):=by
  let _:=A.intrinsicLeafTopology reg
  let Q:=A.patches q.position (A.leaf_subset_regular reg q.mem_leaf)
  obtain ⟨e,r,rp,_,qs,zero,_,same⟩:=A.intrinsicLeaf_chart_at reg q
  have transfer (T:E3→L[ℝ]ℝ) (hm:IsLocalMax (T ∘ coordinateToEuclidean ∘ Q.position) 0):
      IsLocalMax (fun p:IntrinsicBlowdownLeaf A x=>T p.position) q:=by
    have ct:Tendsto e (𝓝 q) (𝓝 0):=zero ▸ e.continuousAt qs
    filter_upwards [e.open_source.mem_nhds qs,ct.eventually (ball_mem_nhds _ rp),ct.eventually hm] with p ps pr bound
    change T (coordinateToEuclidean (Q.position (e p)))≤T (coordinateToEuclidean (Q.position 0)) at bound
    rw [←(show (e.symm (e p)).position=coordinateToEuclidean (Q.position (e p)) from same _ pr),e.left_inv ps] at bound
    exact Q.center ▸ bound
  refine ⟨fun mx=>A.intrinsic_leaf_height_no_local_max reg H varies q (transfer H mx),?_⟩
  intro mn
  have varyNeg:∃u v:IntrinsicBlowdownLeaf A x,(-H) u.position≠(-H) v.position:=by
    obtain ⟨u,v,ne⟩:=varies
    exact ⟨u,v,fun e=>ne (neg_injective e)⟩
  apply A.intrinsic_leaf_height_no_local_max reg (-H) varyNeg q
  apply transfer
  exact mn.neg

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.actual_patch_height_oscillates

