import TwoAxisHelicoid.PaperAffineLeafHeightMinimum
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace Manifold
open scoped Topology RealInnerProductSpace Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

theorem each_linear_physical_height_on_a_true_regular_leaf_obeys_the_maximum_principle_on_every_anchored_compact_intrinsic_region
    {s:PaperSurface}{a:ℕ→ℝ}{l:Ultrafilter ℕ}{S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    {y:E3}(yr:y∈L\S)(T:E3→L[ℝ]ℝ):
    letI:=A.intrinsicLeafTopology yr
    ∀{K:Set (IntrinsicBlowdownLeaf A y)},IsCompact K → ∀{B:ℝ},
      (∃p∈K,T p.position≤B) → (∀p∈frontier K,T p.position≤B) → ∀p∈K,T p.position≤B:=by
  let _:=A.intrinsicLeafTopology yr
  let _:=A.intrinsicLeafChartedSpace yr
  let _:=A.intrinsicLeaf_pathConnected yr
  intro K ck B anchor edge p pk
  let h:=fun z:IntrinsicBlowdownLeaf A y=>T z.position
  have hc:Continuous h:=T.continuous.comp (A.intrinsicLeaf_position_continuous yr)
  obtain ⟨b,bk,bmax⟩:=ck.exists_isMaxOn ⟨p,pk⟩ hc.continuousOn
  have hb:h p≤h b:=bmax pk
  by_cases ib:b∈interior K
  · let f:=fun z:IntrinsicBlowdownLeaf A y=>h z-h b
    have harm(q:IntrinsicBlowdownLeaf A y):HarmonicAt (f ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q):=by
      let e:=chartAt ℂ q
      have data:=(A.intrinsicLeaf_chart_geometry yr e (chart_mem_atlas ℂ q)).2
      have spat:=(physical_geometry_of_harmonic_immersion_chart e data (e.map_source (mem_chart_source ℂ q))).1
      have eq:f ∘ e.symm=fun z=>T ((coordinateToEuclidean ∘ (IntrinsicBlowdownLeaf.cartesian A ∘ e.symm)) z)-h b:=by
        funext z
        exact congrArg (fun v:E3=>T v-h b) (surfaceEuclidean_toCartesian _).symm
      rw [show chartAt ℂ q=e from rfl,eq]
      exact (spat.comp_CLM T).sub (harmonicAt_const (c:=h b))
    let e:=chartAt ℂ b
    have src:b∈e.source:=mem_chart_source ℂ b
    have back:Tendsto e.symm (𝓝 (e b)) (𝓝 b):=by
      simpa only [e.left_inv src] using (e.symm.continuousAt (e.map_source src)).tendsto
    have m:IsLocalMax (f ∘ e.symm) (e b):=by
      filter_upwards [back.eventually (mem_interior_iff_mem_nhds.mp ib)] with z hz
      change h (e.symm z)-h b ≤ h (e.symm (e b))-h b
      rw [e.left_inv src]
      exact sub_le_sub_right (bmax hz) _
    have plateau:=harmonic_eventually_constant_at_local_max (harm b) m
    have seed:f=ᶠ[𝓝 b] 0:=by
      filter_upwards [e.open_source.mem_nhds src,(e.continuousAt src).eventually plateau] with z zs val
      change f (e.symm (e z))=f (e.symm (e b)) at val
      rw [e.left_inv zs,e.left_inv src] at val
      exact val.trans (sub_self _)
    have all:=analytic_equation_continues_in_local_charts (f:=f)
      (fun q=>⟨chartAt ℂ q,mem_chart_source ℂ q,_root_.HarmonicAt.analyticAt (harm q)⟩) seed
    obtain ⟨v,_,below⟩:=anchor
    have eq:h v=h b:=sub_eq_zero.mp (all v)
    exact hb.trans (eq ▸ below)
  · exact hb.trans (edge b ⟨subset_closure bk,ib⟩)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.each_linear_physical_height_on_a_true_regular_leaf_obeys_the_maximum_principle_on_every_anchored_compact_intrinsic_region
