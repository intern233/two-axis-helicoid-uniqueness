import TwoAxisHelicoid.PaperResidualExactComplexHeightsGiveInfinitelyManyRegularAnnularSliceComponentsInEachWindow
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Function Metric
open scoped Topology Manifold ContDiff RealInnerProductSpace

/-- For the actual material end, a single dense G-delta set of complex
affine height values is attained on infinitely many distinct regular
annular slice components in every ideal window and arbitrarily far
from every prescribed physical ball. -/
theorem the_original_end_has_infinitely_many_regular_annular_slice_components_at_residual_exact_complex_heights
    (s:PaperSurface){M:Set E3}(hs:s.image=M)(j:s.carrier≃ₜM)(jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    {N:E3→E3}(normal:IsGeometricUnitNormalField M N){S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S)
    (d:OpenPartialHomeomorph M ℂ){r R:ℝ}(rp:0<r)(rR:r<R)
    (ad:letI:=S;d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)(target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R})
    (cofinal:∀ K : Set M, IsCompact K → ∃ t > r, ∀ z : ℂ, r < ‖z‖ → ‖z‖ < t → d.symm z ∉ K)
    (t:ℝ)(rt:r<t)(tr:t≤R)(U:E3≃ₗᵢ[ℝ]E3)(v:E3)(H:ℂ→ℂ)
    (hol:AnalyticOnNhd ℂ H {z:ℂ|r<‖z‖ ∧ ‖z‖<t})
    (realHeight:∀z:ℂ,r<‖z‖→‖z‖<t→(H z).re=(U (d.symm z:E3)-v) 2):
    let Ω:Set ℂ:={z|r<‖z‖ ∧ ‖z‖<t}
    let h:=fun z:Ω=>(H z).re
    ∃G:Set ℂ,IsGδ G ∧ Dense G ∧ ∀w∈G,
      (∀p q:h ⁻¹' {w.re},(H p.val).im=w.im→(H q.val).im=w.im→q∈connectedComponent p→p=q) ∧
      ∀u:ℂ,‖u‖=r→∀V∈𝓝 u,∀b>r,∀B:ℝ,{z:ℂ|z∈V ∧ z∈Ω ∧ ‖z‖<b ∧
        d.symm z∈d.source ∧ d (d.symm z)=z ∧ B<‖(d.symm z:E3)‖ ∧ H z=w}.Infinite:=by
  intro Ω h
  have tc:∀z∈d.target,r<‖z‖:=fun z hz=>((Set.ext_iff.mp target z).mp hz).1
  obtain ⟨G,gg,gd,all⟩:=residual_complex_heights_have_infinitely_many_distinct_regular_level_components_in_each_ideal_window rp rt H hol (by
    intro u hu V nv w ε ep
    obtain ⟨q,qs,qv,qt,_,near⟩:=at_every_true_round_ideal_mark_each_genuine_complex_affine_height_has_the_entire_complex_plane_as_cluster_values
      s hs j jp normal hS d rp rR ad target cofinal u hu V nv t 0 rt U v H
      (fun z hz zt=>hol z ⟨tc z hz,zt⟩) (fun z hz zt=>realHeight z (tc z hz) zt) w ep
    exact ⟨d (j q),qv,tc _ (d.map_source qs),qt,near⟩)
  have cm:IsClosed M:=hs ▸ (surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding).isClosed_range
  refine ⟨G,gg,gd,?_⟩
  intro w hw
  refine ⟨(all w hw).1,?_⟩
  intro u hu V nv b rb B
  obtain ⟨tB,rB,big⟩:=cofinal (Subtype.val ⁻¹' closedBall (0:E3) B)
    (cm.isClosedEmbedding_subtypeVal.isProperMap.isCompact_preimage (isCompact_closedBall _ _))
  apply ((all w hw).2 u hu V nv (min b tB) (lt_min rb rB)).mono
  rintro z ⟨zV,zΩ,cut,exactH⟩
  have tgt:z∈d.target:=(Set.ext_iff.mp target z).mpr ⟨zΩ.1,zΩ.2.trans_le tr⟩
  refine ⟨zV,zΩ,cut.trans_le (min_le_left _ _),d.map_target tgt,d.right_inv tgt,?_,exactH⟩
  exact lt_of_not_ge fun le=>big z zΩ.1 (cut.trans_le (min_le_right _ _)) (mem_closedBall_zero_iff.mpr le)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_original_end_has_infinitely_many_regular_annular_slice_components_at_residual_exact_complex_heights
