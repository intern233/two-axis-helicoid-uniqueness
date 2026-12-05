import TwoAxisHelicoid.PaperAllOriginalThinMaterialLiftsOfOneTrueNormalProjectedCircleInheritTheExactSamePositiveCompleteReturnRankAndAcquireAShortActualTurnFromAnyOneRankedBufferedLift
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace
open scoped Topology Manifold ContDiff RealInnerProductSpace unitInterval
theorem two_true_transverse_original_material_lifts_of_the_same_projected_path_with_the_same_material_seed_coincide_at_every_parameter
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){a:ℝ}(ap:0<a)
    {m:E3}(unit:‖m‖=1)(κ β:C(unitInterval,s.carrier)):
    let X:=fun p:s.carrier=>a • coordinateToEuclidean (s.position p)
    let P:=concentrationPlaneProjection unit
    κ 0=β 0 → (∀t:unitInterval,P (X (β t))=P (X (κ t))) →
    (∀t:unitInterval,inner ℝ m (N (coordinateToEuclidean (s.position (κ t))))≠0 ∧ inner ℝ m (N (coordinateToEuclidean (s.position (β t))))≠0) →
    ∀t:unitInterval,κ t=β t:=by
  intro X P start same angle
  let H:=fun p:s.carrier=>inner ℝ (X p) m
  let π:=fun x:E3=>x-inner ℝ x m • m
  let _ : T2Space s.carrier:=s.closedEmbedding.isEmbedding.t2Space
  have emb:IsClosedEmbedding X:=(Homeomorph.smulOfNeZero a ap.ne').isClosedEmbedding.comp (surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding)
  let J:=concentrationPlaneInclusion unit
  let γ:C(unitInterval,ℂ):=⟨fun t=>P (X (κ t)),P.continuous.comp (emb.continuous.comp κ.continuous)⟩
  let f:=fun (b:C(unitInterval,s.carrier))=>(⟨fun t=>H (b t),(emb.continuous.comp b.continuous).inner continuous_const⟩:C(unitInterval,ℝ))
  have ident(v:E3):J (P v)=π v:=by
    change (((normalReferencePlaneCoordinates unit) ((normalReferencePlaneCoordinates unit).symm ((normalReferencePlane m).orthogonalProjectionOnto v)):normalReferencePlane m):E3)=_
    rw [LinearIsometryEquiv.apply_symm_apply,normalReferencePlane_projection unit,fixedNormalProjection_apply];rfl
  have spl(v:s.carrier):J (P (X v))+H v • m=X v:=by rw [ident];change X v-H v • m+H v • m=_;abel
  have left(t:unitInterval):J (γ t)+f κ t • m=X (κ t):=spl _
  have right(t:unitInterval):J (γ t)+f β t • m=X (β t):=by
    change J (P (X (κ t)))+H (β t) • m=X (β t)
    rw [←same t,spl]

  obtain ⟨nc,_,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  have yes:=(physical_normal_tracks_agree_or_keep_order (Ω:=univ) isOpen_univ J (fun _=>m) X _ emb J.contDiff.contDiffOn contDiffOn_const nc
    (scaled_original_surface_smooth_normal_chart s orth ap) γ.continuous (fun _=>mem_univ _) (f κ).continuous (f β).continuous
    (fun t=>⟨κ t,left t,(angle t).1⟩) (fun t=>⟨β t,right t,(angle t).2⟩) 0).1
    (show f κ 0=f β 0 from congrArg H start)
  intro t
  apply emb.injective
  rw [←left,←right]
  exact congrArg (fun h:ℝ=>J (γ t)+h • m) (congrFun yes t)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.two_true_transverse_original_material_lifts_of_the_same_projected_path_with_the_same_material_seed_coincide_at_every_parameter
