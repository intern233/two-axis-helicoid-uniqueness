import TwoAxisHelicoid.PaperEveryActualControlledOriginalCurvatureCoreHasTwoStrictlyOppositelyOrientedMacroscopicInterleavingSheetsAndShortPathsToBoth
import TwoAxisHelicoid.PaperAllOriginalSamplesNearNonzeroSingularitiesHaveIntrinsicControlledBlowupPairs
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology ContDiff Manifold ENNReal RealInnerProductSpace

/-- A genuine two-sheeted, opposite-orientation pair at every actual
nonzero singularity and every marked physical sample, with fixed outer
radius and arbitrarily short original paths to both anchors. -/
theorem at_every_nonzero_raw_singularity_all_nearby_samples_reach_two_oppositely_oriented_macroscopic_original_sheets :
    ∀(s:PaperSurface){a:ℕ→ℝ}, (∀i,0<a i) → Tendsto a atTop (𝓝 0) →
    ∀z:E3,z≠0 →
    (∀V∈𝓝 z,∀K:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
        K<surfaceCurvatureScale (fun w=>a i • s.position w) p) →
    ∀{n:ℕ},24≤n → ∀η:ℝ,0<η →
    let X:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
    let Y:=fun i (p:s.carrier)=>a i • s.position p
    let κ:=fun i=>surfaceCurvatureScale (Y i)
    ∃ ε L C : ℝ, 0<ε ∧ ε≤η ∧ 0<L ∧ 1≤C ∧
      (∃ ν:E3→E3,IsGeometricUnitNormalField s.image ν) ∧
      ∀ν:E3→E3, IsGeometricUnitNormalField s.image ν →
      ∀ θ>0,∀ K:ℝ,∃h>0,∀ᶠ i in atTop,∀p:s.carrier,X i p∈ball z h →
      ∃q:s.carrier,HasShortPhysicalPath (X i) p q θ ∧ K<κ i q ∧ 0<κ i q ∧
      ∃pair:OppositelyOrientedOriginalInterleavingSheets s ν (a i) q (C/κ i q) L n ε,
        (∃φ:ℝ,pair.first.α<φ ∧ φ<pair.first.α+2*Real.pi*(n:ℝ) ∧
          HasShortPhysicalPath (X i) p (pair.first.Ψ ((Real.log (C/κ i q):ℂ)+(φ:ℂ)*I)) θ) ∧
        HasShortPhysicalPath (X i) p pair.anchor θ := by
  intro s a ap shr z nz sing n turns η ηp X Y κ
  obtain ⟨ε₀,e₀,pairs⟩ := every_controlled_intrinsic_blowup_core_has_two_genuine_macroscopic_sheets_with_globally_opposite_geometric_orientation
  let E:=2*Real.pi*(n:ℝ)+1
  have Ep:0<E:=by dsimp [E];nlinarith only [mul_nonneg Real.pi_pos.le (Nat.cast_nonneg n : (0:ℝ)≤n)]
  let ε:=min (min ε₀ η) (min (1/1000:ℝ) ((1/100:ℝ)/E))
  have ep:0<ε := lt_min (lt_min e₀ ηp) (lt_min (by norm_num) (div_pos (by norm_num) Ep))
  have et : ε≤η := (min_le_left _ _).trans (min_le_right _ _)
  have ee : ε≤ε₀ := (min_le_left _ _).trans (min_le_left _ _)
  have es : ε≤1/1000 := (min_le_right _ _).trans (min_le_left _ _)
  have etotal:= (le_div_iff₀ Ep).mp ((min_le_right (min ε₀ η) (min (1/1000:ℝ) ((1/100:ℝ)/E))).trans (min_le_right _ _))
  have epsTurns : 2*Real.pi*(n:ℝ)*ε≤1/100 := by change ε*E≤1/100 at etotal;dsimp only [E] at etotal;nlinarith only [etotal,ep]
  obtain ⟨C₁,C₂,C₃,U,J,c1,c2,c3,up,jp,all⟩ := pairs turns ep es ee epsTurns
  obtain ⟨B,bp,gen⟩ := all s
  let R:=‖z‖/32
  have rp:0<R:=div_pos (norm_pos_iff.mpr nz) (by norm_num)
  have cp₂:0<C₂:=by linarith
  have lp:0<R/(2*C₂):=by positivity
  refine ⟨ε,R/(2*C₂),C₁,ep,et,lp,c1,raw_punctured_torus_has_geometric_unit_normal ⟨s,rfl⟩,?_⟩
  intro ν normal θ θp K
  let step:=min (θ/8) R
  have sp:0<step:=lt_min (by positivity) rp
  let A:=max (max K (J/R)) (max ((8*C₂*100*C₁)/R) (max (3*C₁/step) (U/step)))
  have ak : K≤A := (le_max_left _ _).trans (le_max_left _ _)
  have aj : J/R≤A := (le_max_right _ _).trans (le_max_left _ _)
  have ar : (8*C₂*100*C₁)/R≤A := (le_max_left _ _).trans (le_max_right _ _)
  have a3 : 3*C₁/step≤A := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have au : U/step≤A := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  obtain ⟨h,hp,select⟩ := every_genuine_sample_near_a_nonzero_raw_singularity_has_an_intrinsically_controlled_blowup_pair s ap shr z nz sing step sp (U+1) (by linarith) A
  have lim : ∀ᶠ i in atTop, a i*B<R := (tendsto_order.mp (show Tendsto (fun i=>a i*B) atTop (𝓝 0) by simpa using shr.mul_const B)).2 _ rp
  refine ⟨min h R, lt_min hp rp,?_⟩
  filter_upwards [select,lim] with i sel tiny
  intro p pz
  obtain ⟨q,pq,large,pos,ctrl⟩ := sel p (ball_subset_ball (min_le_left _ _) pz)
  have smallJ : J/κ i q<R := (div_lt_iff₀ pos).mpr (by simpa only [mul_comm] using (div_lt_iff₀ rp).mp (aj.trans_lt large))
  have graphRadius : 8*C₂*100*(C₁/κ i q)<R := by
    rw [←mul_div_assoc,div_lt_iff₀ pos]
    have hh:= (div_lt_iff₀ rp).mp (ar.trans_lt large)
    change 8*C₂*100*C₁ < κ i q*R at hh
    linarith only [hh]
  have distQ : dist (X i q) z<2*R := by
    have near:dist (X i p) z<R:=(mem_ball.mp pz).trans_le (min_le_right _ _)
    have path:dist (X i q) (X i p)≤ step:=by simpa only [dist_comm] using pq.dist_le
    linarith only [dist_triangle (X i q) (X i p) z,path,near,min_le_right (θ/8) R]
  have lower:‖z‖≤dist (X i q) z+‖X i q‖:=by simpa only [dist_zero_right,dist_comm z (X i q)] using dist_triangle z (X i q) 0
  have far : a i*B+5*R+J/κ i q≤‖X i q‖:=by dsimp only [R] at *;linarith only [tiny,smallJ,distQ,lower,norm_nonneg z]
  have ex : U/κ i q<R:= by
    apply (div_lt_iff₀ pos).mpr
    have h:U<κ i q*step:=(div_lt_iff₀ sp).mp (au.trans_lt large)
    nlinarith only [h,mul_le_mul_of_nonneg_left (min_le_right (θ/8) R) pos.le]
  obtain ⟨pair,second⟩ := gen ν normal (a i) (ap i) R rp q far pos graphRadius ex ctrl
  obtain ⟨φ,lo,hi,first⟩:=pair.first.inner_anchor
  have d₃ : 3*(C₁/κ i q)≤ step := by rw [←mul_div_assoc,div_le_iff₀ pos];linarith only [(div_lt_iff₀ sp).mp (a3.trans_lt large)]
  have dU : U/κ i q≤ step := (div_le_iff₀ pos).mpr (by linarith only [(div_lt_iff₀ sp).mp (au.trans_lt large)])
  have cost : 2*step≤θ := by linarith only [min_le_left (θ/8) R,θp]
  have short : step≤θ := by linarith only [cost,sp]
  exact ⟨q,pq.mono short,ak.trans_lt large,pos,pair,⟨φ,lo,hi,(pq.trans_double (first.mono d₃)).mono cost⟩,
    (pq.trans_double (second.mono dU)).mono cost⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.at_every_nonzero_raw_singularity_all_nearby_samples_reach_two_oppositely_oriented_macroscopic_original_sheets

