import TwoAxisHelicoid.PaperEverySpecifiedLineHasItsOwnResidualSetOfExactHeightsAtEveryIdealMark
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Function Metric
open scoped Topology Manifold ContDiff RealInnerProductSpace

/-- On *every* prescribed real physical plane, one residual set of
conjugate values recurs exactly, infinitely often at each finite ideal
mark and beyond every Euclidean ball. The same original end and
orientation apply simultaneously to the entire plane. -/
theorem each_exact_physical_height_plane_has_a_residual_set_of_exact_conjugate_values_at_every_ideal_mark_of_the_original_end
    (s:PaperSurface){M:Set E3}(hs:s.image=M)(j:s.carrier≃ₜM)(jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    {N:E3→E3}(normal:IsGeometricUnitNormalField M N){S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S)
    (d:OpenPartialHomeomorph M ℂ){r R:ℝ}(rp:0<r)(rR:r<R)
    (ad:letI:=S;d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)(target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R})
    (cofinal:∀ K : Set M, IsCompact K → ∃ t > r, ∀ z : ℂ, r < ‖z‖ → ‖z‖ < t → d.symm z ∉ K)
    (t:ℝ)(rt:r<t)(tr:t≤R)(U:E3≃ₗᵢ[ℝ]E3)(v:E3)(H:ℂ→ℂ)
    (hol:AnalyticOnNhd ℂ H {z:ℂ|r<‖z‖ ∧ ‖z‖<t})
    (realHeight:∀z:ℂ,r<‖z‖→‖z‖<t→(H z).re=(U (d.symm z:E3)-v) 2):
    ∀c:ℝ,∃G:Set ℝ,IsGδ G ∧ Dense G ∧ ∀y∈G,∀u:ℂ,‖u‖=r→∀V∈𝓝 u,∀b>r,∀B:ℝ,
      {z:ℂ|z∈V ∧ r<‖z‖ ∧ ‖z‖< min t b ∧ d.symm z∈d.source ∧ d (d.symm z)=z ∧ B<‖(d.symm z:E3)‖ ∧
        (U (d.symm z:E3)-v) 2=c ∧ H z=(c:ℂ)+I*(y:ℂ)}.Infinite:=by
  intro c
  have tc:∀z∈d.target,r<‖z‖:=fun z hz=>((Set.ext_iff.mp target z).mp hz).1
  obtain ⟨G,gg,gd,all⟩:=a_residual_set_of_exact_parameters_on_every_prescribed_complex_line_is_seen_at_all_ideal_marks rp H hol (by
    intro u hu V nv w b bn
    obtain ⟨q,qs,qv,qt,_,found⟩:=at_every_true_round_ideal_mark_each_genuine_complex_affine_height_hits_every_prescribed_nontrivial_complex_segment
      s hs j jp normal hS d rp rR ad target cofinal u hu V nv t 0 rt U v H
      (fun z hz zt=>hol z ⟨tc z hz,zt⟩) (fun z hz zt=>realHeight z (tc z hz) zt) w b bn
    exact ⟨d (j q),qv,tc _ (d.map_source qs),qt,found⟩) (c:ℂ) I I_ne_zero
  have cm:IsClosed M:=hs ▸ (surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding).isClosed_range
  refine ⟨G,gg,gd,?_⟩
  intro y gy u hu V nv b rb B
  obtain ⟨tB,rB,big⟩:=cofinal (Subtype.val ⁻¹' closedBall (0:E3) B)
    (cm.isClosedEmbedding_subtypeVal.isProperMap.isCompact_preimage (isCompact_closedBall _ _))
  apply (all y gy u hu V nv (min b tB) (lt_min rb rB)).mono
  rintro z ⟨zV,zr,cut,value⟩
  have zt:=cut.trans_le (min_le_left _ _)
  have lim:=cut.trans_le (min_le_right _ _)
  have tgt:z∈d.target:=(Set.ext_iff.mp target z).mpr ⟨zr,zt.trans_le tr⟩
  refine ⟨zV,zr,lt_min zt (lim.trans_le (min_le_left _ _)),d.map_target tgt,d.right_inv tgt,?_,?_,value⟩
  · exact lt_of_not_ge fun le=>big z zr (lim.trans_le (min_le_right _ _)) (mem_closedBall_zero_iff.mpr le)
  · rw [←realHeight z zr zt,value]
    simp
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.each_exact_physical_height_plane_has_a_residual_set_of_exact_conjugate_values_at_every_ideal_mark_of_the_original_end
