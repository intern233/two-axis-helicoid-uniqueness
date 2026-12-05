import TwoAxisHelicoid.PaperEveryRemoteCurvatureCoreWithOnlyIntrinsicControlReachesByAShortActualPathASuccessorInAnyPrescribedHeightWindowWhoseWholeOwnCurvatureScaleBallRetainsControl
import TwoAxisHelicoid.EmbeddedCurvaturePointPicking
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff

/-- In the prescribed height window one can reset the curvature bound to exactly twice
the successor curvature on a genuine spatial ball of a uniformly positive size in its
own units. The new center remains reachable by a short actual material path. -/
theorem a_shortly_reachable_original_successor_in_a_prescribed_height_window_recovers_a_uniform_double_curvature_ball_measured_in_its_own_units
    (s:PaperSurface)(H:ℝ){ε:ℝ}(ep:0<ε):
    ∃K>0,∃δ>0,∀b>0,∀p:s.carrier,
      let X:=coordinateToEuclidean ∘ s.position
      let W:=fun u:s.carrier=>b • X u
      let κ:=surfaceCurvatureScale (fun u=>b • s.position u)
      K<‖X p‖ → K<b*‖X p‖ → κ p=1 →
      (∀u:s.carrier,HasShortPhysicalPath W p u K→κ u≤2) →
      ∀n:E3,‖n‖=1→∃q:s.carrier,HasShortPhysicalPath W p q K ∧
        |inner ℝ (W q-W p) n-H|<ε ∧ 1<K*κ q ∧ κ q≤2 ∧
        ∀u:s.carrier,dist (W u) (W q)≤δ/κ q → κ u≤2*κ q:=by
  obtain ⟨K,kp,step⟩:=a_remote_intrinsically_controlled_original_core_has_shortly_accessible_comparable_successors_with_controlled_balls_in_their_own_curvature_units s H (half_pos ep) ep
  let d:=ε/8
  have dp:0<d:=by dsimp only [d];positivity
  refine ⟨K,kp,d/K,div_pos dp kp,?_⟩
  intro b scale p X W κ far normalized unit intrinsic n un
  obtain ⟨v,_,hit,cv,win⟩:=step b scale p far normalized unit intrinsic n un
  change 1<K*κ v at cv
  have vp:0<κ v:=by by_contra! non;linarith only [cv,mul_nonpos_of_nonneg_of_nonpos kp.le non]
  have vmax:κ v≤2:=(win v (by rw [dist_self];exact div_pos ep vp)).1
  have emb:IsClosedEmbedding W:=(Homeomorph.smulOfNeZero b scale.ne').isClosedEmbedding.comp
    (surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding)
  have cc:Continuous κ:=by
    have eq:κ=fun u=>surfaceCurvatureScale s.position u/b:=by
      funext u
      simpa only [sub_zero] using positive_surface_dilation_curvature s.regular_charts s.minimal scale 0 u
    rw [eq];exact (surfaceCurvatureScale_continuous s.regular_charts s.minimal).div_const b
  obtain ⟨q,r,rp,rd,near,_,weighted,pos,limit⟩:=closed_embedding_linear_point_selection emb cc v dp vp
  have vq:κ v≤κ q:=by nlinarith only [weighted,mul_le_mul_of_nonneg_right rd pos.le,dp]
  have close:dist (W q) (W v)<ε/κ v:=by
    apply (lt_div_iff₀ vp).mpr
    have bd:=mul_le_mul_of_nonneg_right near vp.le
    have bound:=mul_le_mul_of_nonneg_left vmax (show 0≤2*d by positivity)
    dsimp only [d] at bd bound
    nlinarith only [bd,bound,ep]
  obtain ⟨peak,path⟩:=win q close
  refine ⟨q,path,?_,cv.trans_le (mul_le_mul_of_nonneg_left vq kp.le),peak,?_⟩
  · have lip:=abs_real_inner_le_norm (W q-W v) n
    rw [un,mul_one,inner_sub_left,←dist_eq_norm] at lip
    change |inner ℝ (W v-W p) n-H|<ε/2 at hit
    rw [inner_sub_left] at hit ⊢
    have tri:=abs_sub_le (inner ℝ (W q) n) (inner ℝ (W v) n) (inner ℝ (W p) n+H)
    rw [sub_add_eq_sub_sub,sub_add_eq_sub_sub] at tri
    dsimp only [d] at near
    linarith only [tri,hit,lip,near,ep]
  · intro u hu
    apply limit u (hu.trans ?_)
    apply (div_le_iff₀ pos).mpr
    have lower:1/K≤κ v:=(div_le_iff₀ kp).mpr (by linarith only [cv, mul_comm K (κ v)])
    calc d/K=d*(1/K):=by ring
         _≤d*κ v:=mul_le_mul_of_nonneg_left lower dp.le
         _≤r*κ q:=weighted
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_shortly_reachable_original_successor_in_a_prescribed_height_window_recovers_a_uniform_double_curvature_ball_measured_in_its_own_units

