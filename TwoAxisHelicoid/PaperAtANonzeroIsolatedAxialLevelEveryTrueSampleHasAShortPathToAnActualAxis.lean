import TwoAxisHelicoid.PaperTheGenuineAxialHalfTurnSwapsMaterialSidesPreservesCurvatureAndShortPaths
import TwoAxisHelicoid.PaperAllAnchoredMacroscopicGraphsAtAnAxialSingularityAlignWithItsActualFlatLevel
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- Near a genuine singular point on its own physical Schwarz axis, if its
height level is flat and contains no other singular point, every sufficiently
near original sample admits an arbitrarily short physical path to a genuine
axis. Both the macroscopic graph alignment and the reflection are derived. -/
theorem every_sample_at_a_flat_isolated_axial_singular_level_is_shortly_joined_to_a_true_axis
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    (horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)(vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position)
    {a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(shr:Tendsto a atTop (𝓝 0))
    {S P:Set E3}(A:BlowdownRegularAtlas s a l S P)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈P,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉P,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {z m:E3}{c:ℝ}(axis:m=e1 ∨ m=e3)(nz:z≠0)(fixed:trueMaterialAxisHalfTurn m z=z)
    (sing:∀V∈𝓝 z,∀K:ℝ,∀ᶠ i in atTop,∃q:s.carrier,a i • coordinateToEuclidean (s.position q)∈V ∧
      K<surfaceCurvatureScale (fun p=>a i • s.position p) q)
    (level:inner ℝ z m=c)(flat:IsFlatBlowdownPlane A m c)(unique:∀x∈S,inner ℝ x m=c → x=z):
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    ∀ε>0,∃h>0,∀ᶠ i in (l:Filter ℕ),∀p:s.carrier,X i p∈ball z h →
      ∃w:s.carrier,w∉s.axisComplement ∧ HasShortPhysicalPath (X i) p w ε:=by
  intro X
  obtain ⟨η,ep,_,all⟩:=marked_raw_samples_have_cores_joined_to_all_their_equatorial_high_curvature_copies
  let K:=4+2*Real.pi*(3:ℝ)
  have K1:1<K:=by dsimp [K];linarith [Real.pi_pos]
  let σ:=min (1/1000:ℝ) (η/(2*K))
  have sp:0<σ:=lt_min (by norm_num) (div_pos ep (by linarith))
  have sm:σ≤1/1000:=min_le_left _ _
  have sk:σ*K≤η:=by have a:=(le_div_iff₀ (by linarith:0<2*K)).mp (min_le_right (1/1000:ℝ) (η/(2*K)));change σ*(2*K)≤η at a;linarith
  have se:σ≤η:=by nlinarith [mul_le_mul_of_nonneg_left K1.le sp.le]
  obtain ⟨L,b,c₀,γ,lp,_,cp,gp,choose⟩:=all s A.positive shr z nz sing (N:=3) le_rfl sp sm se
  obtain ⟨δ,dp,tilt⟩:=all_original_anchored_macroscopic_graphs_align_with_the_true_plane s normal finer A regular hits outside level flat unique
    lp sp (by linarith:σ≤1/2) (show 1≤(3:ℕ) by decide)
  obtain ⟨F,_,position,curve,swap⟩:=the_genuine_material_axial_half_turn_preserves_curvature_and_swaps_the_axis_complement_sides s horizontal vertical axis
  have frame(i:ℕ)(p:s.carrier):X i (F p)=trueMaterialAxisHalfTurn m (X i p):=by
    change a i • coordinateToEuclidean (s.position (F p))=trueMaterialAxisHalfTurn m (a i • coordinateToEuclidean (s.position p));rw [position,map_smul]
  intro ε εp
  let e:=min (ε/4) (min (δ/4) (γ/8))
  have epos:0<e:=lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have eε:e≤ε/4:=min_le_left _ _
  have eδ:e≤δ/4:=(min_le_right _ _).trans (min_le_left _ _)
  have eγ:e≤γ/8:=(min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨h,hp,select⟩:=choose e epos (c₀/δ)
  refine ⟨min h e,lt_min hp epos,?_⟩
  filter_upwards [tilt,select.filter_mono finer] with i aligned core
  intro p pn
  obtain ⟨q,G,pq,high,cur,allNear⟩:=core p (ball_subset_ball (min_le_left _ _) pn)
  let κ:=surfaceCurvatureScale (fun w=>a i • s.position w) q
  have lp':0<c₀/κ:=div_pos cp cur
  have ld:c₀/κ<δ:=by apply (div_lt_iff₀ cur).mpr;have u:=(div_lt_iff₀ dp).mp high;linarith
  have qdist:dist (X i q) z<2*e:=by
    have ppos:dist (X i p) z<e:=(mem_ball.mp pn).trans_le (min_le_right _ _)
    linarith [dist_triangle (X i q) (X i p) z,pq.dist_le]
  have fd:dist (X i (F q)) z=dist (X i q) z:=by
    calc
      dist (X i (F q)) z=dist (trueMaterialAxisHalfTurn m (X i q)) (trueMaterialAxisHalfTurn m z):=by rw [frame,fixed]
      _=dist (X i q) z:=(trueMaterialAxisHalfTurn m).dist_map _ _
  have nearF:dist (X i (F q)) (X i q)<γ:=by linarith [dist_triangle (X i (F q)) z (X i q),dist_comm z (X i q)]
  let v:=X i (F q)-X i q
  have iv:inner ℝ v m=0:=by dsimp [v];rw [frame];exact a_true_axis_half_turn_chord_is_perpendicular axis flat.1 _
  have aligned':=aligned q lp' ld (by change dist (X i q) z≤δ;linarith) G v iv
  have actual:surfaceCartesianEquiv v=a i • s.position (F q)-a i • s.position q:=by
    dsimp [v,X];rw [map_sub,map_smul,map_smul];rfl
  rw [actual] at aligned'
  have size:‖v‖=dist (X i (F q)) (X i q):=(dist_eq_norm _ _).symm
  rw [size] at aligned'
  have proj:|(G.T (a i • s.position (F q)-a i • s.position q)) 2|≤η*dist (X i (F q)) (X i q):=
    aligned'.trans (mul_le_mul_of_nonneg_right sk dist_nonneg)
  have close:=allNear (F q) (curve (a i) (A.positive i) q).ge nearF proj
  obtain ⟨w,off,path⟩:=short_path_to_a_side_swapping_image_meets_one_true_axis s swap close
  exact ⟨w,off,(pq.trans_double path).mono (by linarith)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_sample_at_a_flat_isolated_axial_singular_level_is_shortly_joined_to_a_true_axis

