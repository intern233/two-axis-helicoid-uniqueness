import TwoAxisHelicoid.PaperEveryContinuousTransverseMaterialTrackWhoseTruePlaneProjectionHasUniformSpeedHasPhysicalSpeedAtMostFourTimesItsProjectedSpeed
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace
open scoped Topology RealInnerProductSpace unitInterval NNReal ENNReal
theorem a_transverse_actual_once_uniformly_traversed_true_euclidean_circle_has_physical_speed_and_variation_bounded_by_eight_pi_times_its_radius
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){a:ℝ}(ap:0<a)
    {m:E3}(unit:‖m‖=1)(c:ℂ){r:ℝ}(rp:0<r)(U:ℂ→ₗᵢ[ℝ]ℂ)(dir:Bool)(φ:ℝ)(κ:C(unitInterval,s.carrier)):
    let X:=fun v:s.carrier=>a • coordinateToEuclidean (s.position v)
    let P:=concentrationPlaneProjection unit
    (∀t:unitInterval,P (X (κ t))=c+U (circleMap 0 r (φ+2*Real.pi*(if dir then t else unitInterval.symm t).val))) →
    (∀t:unitInterval,1/2≤|inner ℝ m (N (coordinateToEuclidean (s.position (κ t))))|) →
    (∀u t:unitInterval,dist (X (κ u)) (X (κ t))≤(8*Real.pi*r)*dist u t) ∧
      eVariationOn (fun t=>X (κ t)) univ≤ENNReal.ofReal (8*Real.pi*r):=by
  intro X P circle trans
  let v:=fun t:unitInterval=>if dir then t else unitInterval.symm t
  have symDist(u t:unitInterval):|((v u):ℝ)-((v t):ℝ)|=dist u t:=by
    change _=|u.val-t.val|
    cases dir
    · change |(1-u.val)-(1-t.val)|=_
      rw [show 1-u.val-(1-t.val)= -(u.val-t.val) by ring,abs_neg]
    · rfl
  have speed(u t:unitInterval):dist (P (X (κ u))) (P (X (κ t)))≤(2*Real.pi*r)*dist u t:=by
    rw [circle,circle,dist_add_left,U.dist_map]
    have h:=(lipschitzWith_circleMap 0 r).dist_le_mul (φ+2*Real.pi*(v u).val) (φ+2*Real.pi*(v t).val)
    rw [Real.coe_nnabs,abs_of_pos rp,Real.dist_eq,add_sub_add_left_eq_sub,←mul_sub,abs_mul,abs_of_pos Real.two_pi_pos,symDist] at h
    exact h.trans_eq (by ring)
  have bound:=a_continuous_original_track_with_transverse_normals_and_controlled_projected_speed_has_physical_speed_bounded_by_four_times_that_projected_speed s normal ap unit κ speed trans
  have cost(u t:unitInterval):dist (X (κ u)) (X (κ t))≤(8*Real.pi*r)*dist u t:=by
    have q:=bound u t
    convert q using 1
    ring
  let K:ℝ≥0:=⟨8*Real.pi*r,by positivity⟩
  have lip:LipschitzWith K (fun t=>X (κ t)):=LipschitzWith.of_dist_le_mul cost
  let j:unitInterval→ℝ:=Subtype.val
  have mono:Monotone j:=fun _ _ h=>h
  have ud:Icc (0:unitInterval) 1=univ:=eq_univ_of_forall fun t=>⟨t.2.1,t.2.2⟩
  have variation:eVariationOn (id:unitInterval→unitInterval) univ=1:=by
    change eVariationOn j univ=1
    have e:=(mono.monotoneOn univ).eVariationOn_eq (a:=(0:unitInterval)) (b:=1) (mem_univ _) (mem_univ _)
    simpa only [ud,inter_self,show j 1=1 from rfl,show j 0=0 from rfl,sub_zero,ENNReal.ofReal_one] using e
  have result:=lip.lipschitzOnWith.comp_eVariationOn_le (mapsTo_id (s:=(univ:Set unitInterval)))
  refine ⟨cost,?_⟩
  change _≤ENNReal.ofReal (K:ℝ)
  rw [ENNReal.ofReal_coe_nnreal]
  simpa only [comp_id,variation,mul_one] using result
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_transverse_actual_once_uniformly_traversed_true_euclidean_circle_has_physical_speed_and_variation_bounded_by_eight_pi_times_its_radius
