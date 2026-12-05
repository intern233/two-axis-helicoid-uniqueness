import TwoAxisHelicoid.PaperOriginalNormalsFlattenUniformlyOnEachCompactPortionOfARegularFlatLevel
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Complex Metric InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold
/-- Singular points on the tested level can be arbitrary. A physical sample
with a uniform ambient curvature ball cannot approach any of those points. -/
theorem compact_portions_of_any_true_flat_level_control_normals_of_all_samples_with_a_uniform_curvature_ball
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    {a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (sing:∀x∈S,∀V∈𝓝 x,∀K:ℝ,∀ᶠ i in atTop,∃q:s.carrier,a i • coordinateToEuclidean (s.position q)∈V ∧ K<surfaceCurvatureScale (fun p=>a i • s.position p) q)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (miss:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {m:E3}{c:ℝ}(flat:IsFlatBlowdownPlane A m c){K:Set E3}(compact:IsCompact K)
    (plane:∀x∈K,inner ℝ x m=c){ε d:ℝ}(ep:0<ε)(dp:0<d)(C:ℝ):
    let X:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
    ∃U:Set E3,IsOpen U ∧ K⊆U ∧ ∀ᶠ i in (l:Filter ℕ),∀p:s.carrier,X i p∈U →
      (∀q:s.carrier,dist (X i q) (X i p)<d → surfaceCurvatureScale (fun w=>a i • s.position w) q≤C) →
      ‖N (coordinateToEuclidean (s.position p))-m‖<ε ∨ ‖N (coordinateToEuclidean (s.position p))+m‖<ε:=by
  intro X
  let H:=fun i (y:E3)=>∀p:s.carrier,X i p=y →
    (∀q:s.carrier,dist (X i q) (X i p)<d → surfaceCurvatureScale (fun w=>a i • s.position w) q≤C) →
    ‖N (coordinateToEuclidean (s.position p))-m‖<ε ∨ ‖N (coordinateToEuclidean (s.position p))+m‖<ε
  obtain ⟨U,op,sub,ev⟩:=compact_eventual_physical_neighborhood compact H (by
    intro x hx
    by_cases bad:x∈S
    · refine ⟨d/2,half_pos dp,?_⟩
      apply Filter.Eventually.mono (finer (sing x bad (ball x (d/2)) (ball_mem_nhds _ (half_pos dp)) C))
      rintro i ⟨q,hit,high⟩ y hy p eq bound
      have near:dist (X i q) (X i p)<d:=by
        rw [eq]
        have u:dist (X i q) x<d/2:=mem_ball.mp hit
        have v:dist y x<d/2:=mem_ball.mp hy
        linarith only [dist_triangle (X i q) x y,dist_comm x y,u,v]
      exact False.elim (high.not_ge (bound q near))
    · obtain ⟨V,vo,inside,ctl⟩:=compact_regular_flat_level_controls_every_original_normal s normal finer A regular hits miss flat (isCompact_singleton (X:=E3) (x:=x))
        (fun y hy=>by simpa only [mem_singleton_iff.mp hy] using And.intro (plane x hx) bad) ep
      obtain ⟨h,hp,ball⟩:=Metric.isOpen_iff.mp vo x (inside (mem_singleton x))
      refine ⟨h,hp,ctl.mono ?_⟩
      intro i ci y hy p eq _
      exact ci p (show X i p∈V from eq.symm ▸ ball hy))
  exact ⟨U,op,sub,ev.mono fun i ci p hp=>ci (X i p) hp p rfl⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.compact_portions_of_any_true_flat_level_control_normals_of_all_samples_with_a_uniform_curvature_ball
