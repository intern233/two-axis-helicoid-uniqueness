import TwoAxisHelicoid.PaperAtEveryGenuineNonzeroSingularityAllOriginalMaterialNormalsFlattenOnCompactEquatorialWedgesWithUniformPhysicalCurvatureControlAboutTheSameMovingCore
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace
open scoped Topology RealInnerProductSpace
theorem at_every_nonzero_flat_level_singularity_all_nearly_equatorial_pointed_annuli_have_one_proportional_physical_buffer_of_uniform_original_transversality
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(sh:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V ):
    let X:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
    ∃η>0,η≤1/64 ∧ ∀{n o:E3},o∈S → o≠0 → IsFlatBlowdownPlane A n (inner ℝ o n) →
      ∀r>0,3*r<‖o‖/4 → ∀ᶠ i in (l:Filter ℕ),∀q x:E3,dist q o≤η*r →
        r≤dist x q → dist x q≤2*r → |inner ℝ (x-q) n|≤η*r → ∀p:s.carrier,dist (X i p) x≤8*η*r →
        1/2≤|inner ℝ n (N (coordinateToEuclidean (s.position p)))| ∧
          dist (X i p) o*surfaceCurvatureScale (fun w=>a i • s.position w) p≤96:=by
  intro X
  obtain ⟨γ,gp,wedge⟩:=all_original_material_has_arbitrarily_small_normal_tilt_and_scale_invariant_curvature_on_equatorial_wedges_about_each_actual_nonzero_blowdown_singularity s normal finer sh A blow regular hits outside (1/2) (by norm_num)
  let η:=min (γ/32) (1/64:ℝ)
  have ep:0<η:=lt_min (by positivity) (by norm_num)
  have small:η≤1/64:=min_le_right _ _
  have rel:η≤γ/32:=min_le_left _ _
  obtain ⟨_,nu,_⟩:=original_geometric_normal_in_physical_chart s rfl normal
  refine ⟨η,ep,small,?_⟩
  intro n o so nz flat r rp room
  let D:=closedBall o (3*r) ∩ {y:E3|r/2≤dist y o ∧ |inner ℝ (y-o) n|≤γ*dist y o}
  have closed:IsClosed {y:E3|r/2≤dist y o ∧ |inner ℝ (y-o) n|≤γ*dist y o}:=
    (isClosed_le continuous_const (continuous_id.dist continuous_const)).inter (isClosed_le (((continuous_id.sub continuous_const).inner continuous_const).abs) (continuous_const.mul (continuous_id.dist continuous_const)))
  have compact:IsCompact D:=(isCompact_closedBall _ _).inter_right closed
  obtain ⟨δ,dp,ctl⟩:=wedge so nz flat D compact (fun y h=>⟨dist_pos.mp ((half_pos rp).trans_le h.2.1),(mem_closedBall.mp h.1).trans_lt room,h.2.2⟩)
  filter_upwards [ctl] with i raw q x core low high narrow p near
  let y:=X i p
  change dist y x≤8*η*r at near
  have budget:η*r≤r/64:=by nlinarith only [mul_le_mul_of_nonneg_right small rp.le]
  have limit:32*(η*r)≤γ*r:=by nlinarith only [mul_le_mul_of_nonneg_right rel rp.le]
  have low':r/2≤dist y o:=by
    linarith only [dist_triangle x y q,dist_triangle y o q,dist_comm x y,dist_comm o q,near,core,low,budget,rp]
  have high':dist y o≤3*r:=by linarith only [dist_triangle y x o,dist_triangle x q o,near,high,core,budget,rp]
  have bounded(u v:E3):|inner ℝ (u-v) n|≤dist u v:=by simpa only [flat.1,mul_one,dist_eq_norm] using abs_real_inner_le_norm (u-v) n
  have tilt:|inner ℝ (y-o) n|≤γ*dist y o:=by
    have eq:inner ℝ (y-o) n=inner ℝ (y-x) n+inner ℝ (x-q) n+inner ℝ (q-o) n:=by simp only [inner_sub_left];ring
    rw [eq]
    have A:=abs_add_le (inner ℝ (y-x) n+inner ℝ (x-q) n) (inner ℝ (q-o) n)
    have B:=abs_add_le (inner ℝ (y-x) n) (inner ℝ (x-q) n)
    linarith only [A,B,bounded y x,bounded q o,near,core,narrow,limit,mul_le_mul_of_nonneg_left low' gp.le,mul_pos ep rp]
  have atY:=raw y ⟨mem_closedBall.mpr high',low',tilt⟩ p (show dist (X i p) y<δ by simpa only [y,dist_self] using dp)
  have gap:=norm_sub_norm_le n (unorientedNormalProj (N (coordinateToEuclidean (s.position p))) n)
  have projected:‖unorientedNormalProj (N (coordinateToEuclidean (s.position p))) n‖=|inner ℝ n (N (coordinateToEuclidean (s.position p)))|:=by
    have uv:‖N (coordinateToEuclidean (s.position p))‖=1:=nu p
    rw [unorientedNormalProj_apply,norm_smul,Real.norm_eq_abs,uv,mul_one,real_inner_comm]
  rw [flat.1,projected] at gap
  exact ⟨by linarith only [gap,atY.1],atY.2⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.at_every_nonzero_flat_level_singularity_all_nearly_equatorial_pointed_annuli_have_one_proportional_physical_buffer_of_uniform_original_transversality
