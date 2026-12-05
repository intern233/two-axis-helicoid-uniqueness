import TwoAxisHelicoid.PaperAtEveryGenuineNonzeroSingularityAllOriginalMaterialNormalsFlattenOnCompactEquatorialWedgesWithUniformPhysicalCurvatureControlAboutTheSameMovingCore
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function InnerProductSpace
open scoped Topology RealInnerProductSpace Manifold ContDiff

theorem the_actual_annular_equatorial_cones_based_at_any_chosen_material_sequence_approaching_a_nonzero_singularity_have_uniform_original_normal_tilt_and_curvature
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(sh:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V):
    let X:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
    ∀ε>0,∃η>0,∀{n o:E3},o∈S → o≠0 → IsFlatBlowdownPlane A n (inner ℝ o n) →
      ∀b:ℕ→s.carrier,Tendsto (fun i=>X i (b i)) (l:Filter ℕ) (𝓝 o) →
      ∀R:ℝ,R<‖o‖/4 → ∀r>0,∀ᶠ i in (l:Filter ℕ),∀p:s.carrier,
        r≤dist (X i p) (X i (b i)) → dist (X i p) (X i (b i))≤R →
        |inner ℝ (X i p-X i (b i)) n|≤η*dist (X i p) (X i (b i)) →
        ‖n-unorientedNormalProj (N (coordinateToEuclidean (s.position p))) n‖<ε ∧
        dist (X i p) (X i (b i))*surfaceCurvatureScale (fun q=>a i • s.position q) p≤192:=by
  intro X ε ep
  obtain ⟨η,hp,all⟩:=all_original_material_has_arbitrarily_small_normal_tilt_and_scale_invariant_curvature_on_equatorial_wedges_about_each_actual_nonzero_blowdown_singularity s normal finer sh A blow regular hits outside ε ep
  refine ⟨η,hp,?_⟩
  intro n o so onz flat b cv R low r rp
  let D:=closedBall o R ∩ ({x:E3|r≤dist x o} ∩ {x:E3| |inner ℝ (x-o) n|≤η*dist x o})
  have compact:IsCompact D:=(isCompact_closedBall o R).inter_right
    ((isClosed_le continuous_const (continuous_id.dist continuous_const)).inter
      (isClosed_le (((continuous_id.sub continuous_const).inner continuous_const).abs) (continuous_const.mul (continuous_id.dist continuous_const))))
  have free(x:E3)(hx:x∈D):x≠o ∧ dist x o<‖o‖/4 ∧ |inner ℝ (x-o) n|≤η*dist x o:=by
    exact ⟨dist_pos.mp (rp.trans_le hx.2.1),(mem_closedBall.mp hx.1).trans_lt low,hx.2.2⟩
  obtain ⟨δ,δp,event⟩:=all so onz flat D compact free
  have close:=cv.eventually (ball_mem_nhds o (lt_min δp (half_pos rp)))
  filter_upwards [event,close] with i control near p far small slim
  let y:=o+(X i p-X i (b i))
  have sep:dist y o=dist (X i p) (X i (b i)):=by rw [dist_eq_norm,dist_eq_norm];congr 1;dsimp [y];abel
  have ht:inner ℝ (y-o) n=inner ℝ (X i p-X i (b i)) n:=by dsimp only [y];rw [add_sub_cancel_left]
  have yd:y∈D:=by
    refine ⟨mem_closedBall.mpr (sep.trans_le small),show r≤dist y o from sep.symm ▸ far,?_⟩
    change |inner ℝ (y-o) n|≤η*dist y o
    rwa [ht,sep]
  have trans:dist (X i p) y=dist (X i (b i)) o:=by rw [dist_eq_norm,dist_eq_norm];congr 1;dsimp [y];abel
  have d0:=mem_ball.mp near
  have bnd:=control y yd p (trans.trans_lt (d0.trans_le (min_le_left _ _)))
  refine ⟨bnd.1,?_⟩
  have t:=dist_triangle (X i p) o (X i (b i))
  rw [dist_comm o (X i (b i))] at t
  have little:=d0.trans_le (min_le_right _ _)
  have d:dist (X i p) (X i (b i))≤2*dist (X i p) o:=by linarith only [t,little,far]
  have cap:=bnd.2
  have k:=surfaceCurvatureScale_nonnegative (fun q=>a i • s.position q) p
  nlinarith only [mul_le_mul_of_nonneg_right d k,cap]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_actual_annular_equatorial_cones_based_at_any_chosen_material_sequence_approaching_a_nonzero_singularity_have_uniform_original_normal_tilt_and_curvature
