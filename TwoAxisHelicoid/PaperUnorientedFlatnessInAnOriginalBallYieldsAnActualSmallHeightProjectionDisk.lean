import TwoAxisHelicoid.PaperOriginalSurfaceCarriesRadialLiftsRelativeToAnyPrescribedUnitPlane
import TwoAxisHelicoid.PaperPrescribedPlanarLiftsHaveSharpTransverseHeightControl
import TwoAxisHelicoid.PaperFiniteRadialTiltConformalEnd
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function InnerProductSpace
open scoped Topology RealInnerProductSpace unitInterval
/-- Lift every displacement in a prescribed tangent plane to the same original
material sheet. A disjunction between the two normal signs is sufficient in
the entire working ball. The height error is uniform for the full planar disk. -/
theorem a_physical_ball_with_small_unoriented_tilt_carries_a_genuine_projection_disk_at_its_mark
    (s:PaperSurface)(N:s.carrier→E3)(nc:Continuous N)(unit:∀q,‖N q‖=1)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    (p:s.carrier){m:E3}(mu:‖m‖=1){r η:ℝ}(rp:0<r)(sp:η≤1/4)
    (anchor:‖N p-m‖<η)
    (cone:∀q:s.carrier,dist (coordinateToEuclidean (s.position q)) (coordinateToEuclidean (s.position p))<4*r →
      ‖N q-m‖<η ∨ ‖N q+m‖<η):
    let X:=coordinateToEuclidean ∘ s.position
    ∃F:E3→s.carrier,F 0=p ∧ ContinuousOn F (ball 0 r) ∧
      ∀u∈ball (0:E3) r,inner ℝ u m=0 →
        fixedNormalProjection m (X (F u)-X p)=u ∧
        |inner ℝ m (X (F u)-X p)|≤4*η*‖u‖:=by
  intro X
  obtain ⟨γ,start,der,travel,cont⟩:=original_surface_radial_lifts_for_any_prescribed_unit_reference_normal
    s.closedEmbedding s.regular_charts s.minimal nc unit orth m mu p rp
  let emb:IsEmbedding X:=surfaceCartesianEquiv.symm.toHomeomorph.isEmbedding.comp s.closedEmbedding.isEmbedding
  have zero:γ 0 1=p:=by
    apply emb.injective
    exact dist_eq_zero.mp (le_antisymm (by simpa only [norm_zero,mul_zero,zero_mul] using travel (0:E3) 1 (right_mem_Icc.mpr zero_le_one)) dist_nonneg)
  refine ⟨fun u=>γ u 1,zero,cont,?_⟩
  intro u hu tangent
  have mem{t:ℝ}(ht:t∈Icc (0:ℝ) 1):t∈Ioo (-1:ℝ) 2:=⟨by linarith [ht.1],by linarith [ht.2]⟩
  have gc:Continuous (fun t:unitInterval=>γ u (t:ℝ)):=continuousOn_iff_continuous_domRestrict.mp
    (show ContinuousOn (γ u) (Icc (0:ℝ) 1) from fun t ht=>(emb.isInducing.continuousAt_iff.mpr (der u t (mem ht)).continuousAt).continuousWithinAt)
  let V:=fun t:unitInterval=>N (γ u (t:ℝ))
  have cV:Continuous V:=nc.comp gc
  have near(t:unitInterval):coreNormalDistance (V t) m<η:=by
    apply min_lt_iff.mpr
    apply cone
    have b:=travel u t t.property
    have b1:4*‖u‖*(t:ℝ)≤4*‖u‖:=mul_le_of_le_one_right (by positivity) t.property.2
    exact b.trans_lt (b1.trans_lt (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hu) (by norm_num)))
  have begin:dist (V 0) m<η:=by
    change dist (N (γ u 0)) m<η
    rw [start,dist_eq_norm];exact anchor
  have oriented:=preconnected_oriented_normal_choice (W:=(univ:Set unitInterval)) isPreconnected_univ
    cV mu (by linarith : η≤1) (fun t _=>near t) (mem_univ (0:unitInterval)) begin
  have h:=a_lifted_planar_segment_has_exact_projection_and_tilt_controlled_height mu (fun t _=>unit (γ u t))
    tangent sp (fun t ht=>by simpa only [V,dist_eq_norm] using (oriented (⟨t,ht⟩:unitInterval) (mem_univ _)).le) (fun t ht=>der u t (mem ht))
  simpa only [X,Function.comp_apply,start] using h
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_physical_ball_with_small_unoriented_tilt_carries_a_genuine_projection_disk_at_its_mark
