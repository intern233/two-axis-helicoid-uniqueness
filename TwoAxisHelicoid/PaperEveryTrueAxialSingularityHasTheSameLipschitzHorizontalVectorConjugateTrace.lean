import TwoAxisHelicoid.PaperTrueVectorAxisTailsHaveOneLipschitzVectorBlowdownTraceOnTheWholeLine
import TwoAxisHelicoid.PaperEveryTrueVectorCompanionNearAnAxialSingularityTracksTheExactOriginalAxisTrace
import TwoAxisHelicoid.PaperEveryOriginalMaterialSampleAtAnyNonzeroPointOfTheTrueAxisHasZeroAxialConjugateLimit
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace NNReal

/-- On the original ultrafilter all three components of the companion
converge at each nonzero true axial singularity to the same globally
1-Lipschitz transverse vector curve. -/
theorem every_original_sample_at_every_nonzero_true_axial_singularity_has_one_common_horizontal_lipschitz_vector_trace
    (s:PaperSurface){K:Set s.carrier}(ck:IsCompact K)(Y R:s.carrier→Fin 3→ℝ)
    (law:∀ (p:ℂ→s.carrier)(u:ℂ),p u∉K → DifferentiableAt ℝ (s.position ∘ p) u →
      DifferentiableAt ℝ (Y ∘ p) u ∧ ∀v:ℂ,
        fderiv ℝ (Y ∘ p) u v= -(R (p u) ⨯₃ fderiv ℝ (s.position ∘ p) u v) ∧
        ‖coordinateToEuclidean (fderiv ℝ (Y ∘ p) u v)‖=‖coordinateToEuclidean (fderiv ℝ (s.position ∘ p) u v)‖)
    {N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    (horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)(vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position)
    {a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(shr:Tendsto a atTop (𝓝 0))
    {S P:Set E3}(A:BlowdownRegularAtlas s a l S P)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈P,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉P,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {m:E3}(axis:m=e1 ∨ m=e3)(flat:IsFlatBlowdownPlane A m 0)
    (conf:∀z∈S,z=inner ℝ z m • m ∧ IsFlatBlowdownPlane A m (inner ℝ z m))
    (entire:∀t:ℝ,t • m∈S):
    ∃G:ℝ→E3,G 0=0 ∧ LipschitzWith 1 G ∧ (∀t:ℝ,inner ℝ m (G t)=0) ∧
      ∀t:ℝ,t≠0 → ∀q:ℕ→s.carrier,
        Tendsto (fun i=>a i • coordinateToEuclidean (s.position (q i))) (l:Filter ℕ) (𝓝 (t • m)) →
        Tendsto (fun i=>a i • coordinateToEuclidean (Y (q i))) (l:Filter ℕ) (𝓝 (G t)):=by
  have line(u:ℝ):u • m∈s.image:=by
    obtain ⟨p,hp⟩:=all_scaled_genuine_axes_contain_their_entire_physical_lines s horizontal vertical axis zero_lt_one u
    exact ⟨p,by change coordinateToEuclidean (s.position p)=u • m;simpa only [one_smul] using hp⟩
  obtain ⟨γ,_,physical,B,_,C,cp,tails,cap⟩:=entire_material_axis_conjugate_is_lipschitz_at_both_ends_and_has_linear_vector_growth
    s ck Y (fun p u off d=>let dd:=law p u off d;⟨dd.1,fun v=>(dd.2 v).2.le⟩) m flat.1 line
  obtain ⟨G,g0,lip,_,gt⟩:=uniformly_rescaled_lipschitz_axis_tails_have_a_single_global_lipschitz_vector_trace
    l A.positive (shr.mono_left finer) (fun t=>coordinateToEuclidean (Y (γ t))) cp tails cap
  let w:=fun t i=>γ (t/a i)
  have exactX(t:ℝ)(i:ℕ):a i • coordinateToEuclidean (s.position (w t i))=t • m:=by
    dsimp only [w];rw [physical,smul_smul,show a i*(t/a i)=t from by field_simp [(A.positive i).ne']]
  have full(t:ℝ)(tn:t≠0)(q:ℕ→s.carrier)
      (cv:Tendsto (fun i=>a i • coordinateToEuclidean (s.position (q i))) (l:Filter ℕ) (𝓝 (t • m))):
      Tendsto (fun i=>a i • coordinateToEuclidean (Y (q i))) (l:Filter ℕ) (𝓝 (G t)):=by
    have small:=every_original_sample_at_a_nonzero_true_axial_singularity_tracks_the_exact_vector_conjugate_on_the_axis
      s ck Y R law normal horizontal vertical finer shr A blow regular hits outside axis flat conf t tn (entire t) q (w t) cv (exactX t)
    have right:Tendsto (fun i=>a i • coordinateToEuclidean (Y (w t i))) (l:Filter ℕ) (𝓝 (G t)):=gt t
    apply right.congr_dist
    simpa only [dist_comm (a _ • coordinateToEuclidean (Y (w t _))) (a _ • coordinateToEuclidean (Y (q _)))] using small
  refine ⟨G,g0,lip,?_,full⟩
  intro t
  by_cases tz:t=0
  · rw [tz,g0,inner_zero_right]
  · have cv:Tendsto (fun i=>a i • coordinateToEuclidean (s.position (w t i))) (l:Filter ℕ) (𝓝 (t • m)):=
      tendsto_const_nhds.congr (fun i=>(exactX t i).symm)
    have norm:=every_original_material_sample_at_any_nonzero_true_axis_point_has_vanishing_axial_conjugate
      s ck Y R law normal horizontal vertical finer shr A blow regular hits outside axis flat conf t tz (w t) cv
    exact tendsto_nhds_unique ((tendsto_const_nhds (x:=m)).inner (full t tz (w t) cv)) norm
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_original_sample_at_every_nonzero_true_axial_singularity_has_one_common_horizontal_lipschitz_vector_trace

