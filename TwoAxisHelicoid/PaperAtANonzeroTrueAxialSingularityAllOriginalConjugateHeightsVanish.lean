import TwoAxisHelicoid.PaperShortExactAxisAccessForcesUniformVanishingOfTheTrueAxialConjugate
import TwoAxisHelicoid.PaperEveryOriginalSampleNearANonzeroAxialSingularityHasShortPathToItsExactAxisPoint
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace Matrix
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- At each nonzero isolated axial singular level, no selection of the
physical sheet or side is needed: the axial component of the same
original end companion converges uniformly to zero at all nearby marks. -/
theorem all_actual_original_companion_heights_vanish_at_a_nonzero_flat_axial_singularity
    (s:PaperSurface){K:Set s.carrier}(core:IsCompact K)(Y R:s.carrier→Fin 3→ℝ)
    (law:∀(p:ℂ→s.carrier)(u:ℂ),p u∉K→DifferentiableAt ℝ (s.position ∘ p) u→
      DifferentiableAt ℝ (Y ∘ p) u ∧ ∀v:ℂ,fderiv ℝ (Y ∘ p) u v= -(R (p u) ⨯₃ fderiv ℝ (s.position ∘ p) u v) ∧
      ‖coordinateToEuclidean (fderiv ℝ (Y ∘ p) u v)‖=‖coordinateToEuclidean (fderiv ℝ (s.position ∘ p) u v)‖)
    {N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    (horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)(vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position)
    {a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(shr:Tendsto a atTop (𝓝 0))
    {S P:Set E3}(A:BlowdownRegularAtlas s a l S P)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈P,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉P,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {m:E3}(axis:m=e1 ∨ m=e3)(t:ℝ)(tn:t≠0)
    (sing:∀V∈𝓝 (t • m),∀K:ℝ,∀ᶠ i in atTop,∃q:s.carrier,a i • coordinateToEuclidean (s.position q)∈V ∧
      K<surfaceCurvatureScale (fun p=>a i • s.position p) q)
    (flat:IsFlatBlowdownPlane A m t)(unique:∀x∈S,inner ℝ x m=t → x=t • m):
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    (∀ε>0,∃r>0,∀ᶠ i in (l:Filter ℕ),∀p:s.carrier,X i p∈ball (t • m) r→
      |inner ℝ m (a i • coordinateToEuclidean (Y p))|<ε) ∧
    ∀p:ℕ→s.carrier,Tendsto (fun i=>X i (p i)) (l:Filter ℕ) (𝓝 (t • m))→
      Tendsto (fun i=>inner ℝ m (a i • coordinateToEuclidean (Y (p i)))) (l:Filter ℕ) (𝓝 0):=by
  intro X
  have line(u:ℝ):u • m∈s.image:=by
    obtain ⟨p,eq⟩:=all_scaled_genuine_axes_contain_their_entire_physical_lines s horizontal vertical axis zero_lt_one u
    exact ⟨p,by change coordinateToEuclidean (s.position p)=u • m;simpa only [one_smul] using eq⟩
  have all:=exact_material_axis_access_forces_uniform_vanishing_of_the_original_axial_conjugate s core Y R law m flat.1 line
    A.positive (shr.mono_left finer) t tn
    (every_sample_at_a_flat_axial_singularity_is_shortly_joined_to_the_exact_physical_axis_point s normal horizontal vertical finer shr A
      regular hits outside axis t tn sing flat unique)
  refine ⟨all,?_⟩
  intro p cv
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  obtain ⟨r,rp,uniform⟩:=all ε ep
  filter_upwards [uniform,cv.eventually (ball_mem_nhds _ rp)] with i un near
  simpa only [Real.dist_eq,sub_zero] using un (p i) near
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.all_actual_original_companion_heights_vanish_at_a_nonzero_flat_axial_singularity

