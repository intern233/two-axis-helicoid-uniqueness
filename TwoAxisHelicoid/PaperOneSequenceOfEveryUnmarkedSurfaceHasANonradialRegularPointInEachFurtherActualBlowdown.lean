import TwoAxisHelicoid.PaperFiniteOriginalRadialTiltWouldCollapseAnEntireUnmarkedBlowdownOntoOnePlaneAndExcludeEveryNonzeroSingularity
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- One sequence of physical scales is incompatible with radial tangency on
the entire regular part of any atlas extracted from it. -/
theorem every_unmarked_original_surface_has_one_scale_sequence_for_which_each_further_actual_blowdown_contains_a_nonradial_regular_point
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N):
    ∃a:ℕ→ℝ,(∀i,0<a i) ∧ Tendsto a atTop (𝓝 0) ∧
    ∀(f:ℕ→ℕ),StrictMono f → ∀{l:Ultrafilter ℕ},(l:Filter ℕ)≤atTop →
    ∀{S L:Set E3}(A:BlowdownRegularAtlas s (a ∘ f) l S L),
    (∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a (f i) • coordinateToEuclidean (s.position p)∈V ∧
      B<surfaceCurvatureScale (fun q=>a (f i) • s.position q) p) →
    (∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a (f i) • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a (f i) • s.position q) p≤B) →
    (∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a (f i) • coordinateToEuclidean (s.position p)∈V) →
    (∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a (f i) • coordinateToEuclidean (s.position p)∉V) →
    ∃x:E3,∃hx:x∈L\S,x≠0 ∧ inner ℝ x (euclideanUnitChartNormal (A.patches x hx).position 0)≠0:=by
  classical
  obtain ⟨a,ap,sh,all⟩:=some_original_scale_sequence_forces_a_nonzero_singularity_or_a_uniformly_different_regular_normal_for_every_axis s normal
  refine ⟨a,ap,sh,?_⟩
  intro f inc l finer S L A blow reg hits outside
  by_contra! radial
  obtain ⟨m,plane,exactL,iso⟩:=radial_tangency_at_every_regular_point_collapses_the_original_blowdown_to_one_central_plane_and_rules_out_nonzero_singularities s finer (sh.comp inc.tendsto_atTop) A blow reg hits outside radial
  obtain ⟨x,xl,lo,_,alt⟩:=all f inc finer A reg hits outside m plane.1
  have nz:x≠0:=norm_pos_iff.mp ((Real.exp_pos _).trans_le lo)
  rcases alt with sx|⟨hx,angle⟩
  · exact nz (iso sx)
  have lev:inner ℝ x m=0:=(Set.ext_iff.mp exactL x).mp xl
  have sign:=A.given_normal_eq_chart_sign hx plane.1 (plane.2.2.2 x hx lev x (A.mem_leaf_self x))
  let b:=euclideanUnitChartNormal (A.patches x hx).position 0
  change m=b ∨ m= -b at sign
  change 1/8≤dist b m ∧ 1/8≤dist b (-m) at angle
  rcases sign with e|e
  · have h:=angle.1;rw [e,dist_self] at h;norm_num at h
  · have h:=angle.2;rw [e,neg_neg,dist_self] at h;norm_num at h

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_unmarked_original_surface_has_one_scale_sequence_for_which_each_further_actual_blowdown_contains_a_nonradial_regular_point
