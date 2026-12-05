import TwoAxisHelicoid.PaperEveryNearbyMaterialSampleAtEveryNonzeroRawSingularityReachesOppositelyOrientedMacroscopicSheetsOnTheSameOriginalBlowupPair
import TwoAxisHelicoid.PaperTheTruePhysicalEndCompanionHasTheSameAmbientGeometricUnitNormalOnTheEntireOriginalSurface
import TwoAxisHelicoid.PaperAwayFromTheOriginEveryScaledOriginalShortPathControlsConjugate
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex Matrix InnerProductSpace
open scoped Matrix Topology RealInnerProductSpace ContDiff Manifold
/-- An actual geometric normal and its conjugate agree at both anchors
of each oppositely oriented blowup pair in the joint spatial limit.
Everything is anchored to the chosen original material sample. -/
theorem the_same_original_end_companion_and_normal_anchor_both_genuine_oppositely_oriented_sheets_at_every_nonzero_blowdown_singularity
    (s:PaperSurface) :
    ∃ (K:Set s.carrier)(Q:s.carrier→Fin 3→ℝ)(ν:E3→E3),IsCompact K ∧ IsGeometricUnitNormalField s.image ν ∧
    (∀ (p:ℂ→s.carrier) (u:ℂ),p u∉K→DifferentiableAt ℝ (s.position ∘ p) u→
      DifferentiableAt ℝ (Q ∘ p) u ∧ ∀v:ℂ,
        fderiv ℝ (Q ∘ p) u v= -(surfaceCartesianEquiv (ν (coordinateToEuclidean (s.position (p u)))) ⨯₃ fderiv ℝ (s.position ∘ p) u v) ∧
        ‖coordinateToEuclidean (fderiv ℝ (Q ∘ p) u v)‖=‖coordinateToEuclidean (fderiv ℝ (s.position ∘ p) u v)‖) ∧
    ∀{a:ℕ→ℝ},(∀i,0<a i)→Tendsto a atTop (𝓝 0)→∀z:E3,z≠0→
    (∀V∈𝓝 z,∀K:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
        K<surfaceCurvatureScale (fun w=>a i • s.position w) p) →
    ∀{n:ℕ},24≤n → ∀η:ℝ,0<η →
    let X:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
    let Y:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (Q p)
    let κ:=fun i=>surfaceCurvatureScale (fun w=>a i • s.position w)
    ∃ ε L C : ℝ,0<ε ∧ ε≤η ∧ 0<L ∧ 1≤C ∧
    ∀ θ>0,∀ H:ℝ,∃h>0,∀ᶠ i in atTop,∀p:s.carrier,X i p∈ball z h →
      ∃q:s.carrier,HasShortPhysicalPath (X i) p q θ ∧ H<κ i q ∧ 0<κ i q ∧ dist (Y i q) (Y i p)≤θ ∧
      ∃pair:OppositelyOrientedOriginalInterleavingSheets s ν (a i) q (C/κ i q) L n ε,
        (∃φ:ℝ,pair.first.α<φ ∧ φ<pair.first.α+2*Real.pi*(n:ℝ) ∧
          let v:=pair.first.Ψ ((Real.log (C/κ i q):ℂ)+(φ:ℂ)*I)
          HasShortPhysicalPath (X i) p v θ ∧ dist (Y i v) (Y i p)≤θ) ∧
        HasShortPhysicalPath (X i) p pair.anchor θ ∧ dist (Y i pair.anchor) (Y i p)≤θ := by
  obtain ⟨K,Q,ν,kc,normal,law⟩:=an_arbitrary_original_surface_has_an_actual_end_conjugate_with_a_single_ambient_geometric_normal_for_all_material_parameters s
  refine ⟨K,Q,ν,kc,normal,law,?_⟩
  intro a ap shr z nz sing n turns η ep X Y κ
  obtain ⟨ε,L,C,sp,small,lp,cp,_,all⟩:=at_every_nonzero_raw_singularity_all_nearby_samples_reach_two_oppositely_oriented_macroscopic_original_sheets s ap shr z nz sing turns η ep
  let r:=‖z‖/4
  have zp:=norm_pos_iff.mpr nz
  have rp:0<r:=by dsimp [r];positivity
  have away:2*r<‖z‖:=by dsimp [r];linarith
  have lips:=scaled_original_end_companion_short_path_control_near_nonzero_point s kc Q (fun p u h diff=>⟨(law p u h diff).1,fun v=>((law p u h diff).2 v).2.le⟩) shr z away
  refine ⟨ε,L,C,sp,small,lp,cp,?_⟩
  intro θ θp H
  let step:=min θ r
  obtain ⟨h,hp,findPair⟩:=all ν normal step (lt_min θp rp) H
  refine ⟨min h r,lt_min hp rp,?_⟩
  filter_upwards [findPair,lips] with i select bound
  intro p pz
  obtain ⟨q,pq,big,pos,pair,⟨φ,lo,hi,first⟩,second⟩:=select p (ball_subset_ball (min_le_left _ _) pz)
  have loc:dist (X i p) z≤r:=(mem_ball.mp pz).le.trans (min_le_right _ _)
  have distance(w:s.carrier)(path:HasShortPhysicalPath (X i) p w step):dist (Y i w) (Y i p)≤θ:=
    (bound p w _ loc (min_le_right _ _) path).trans (min_le_left _ _)
  exact ⟨q,pq.mono (min_le_left _ _),big,pos,distance q pq,pair,⟨φ,lo,hi,first.mono (min_le_left _ _),distance _ first⟩,
    second.mono (min_le_left _ _),distance _ second⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_same_original_end_companion_and_normal_anchor_both_genuine_oppositely_oriented_sheets_at_every_nonzero_blowdown_singularity

