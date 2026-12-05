import TwoAxisHelicoid.PaperEveryOriginalSampleNearANonzeroAxialSingularityHasShortPathToItsExactAxisPoint
import TwoAxisHelicoid.PaperAwayFromTheOriginEveryScaledOriginalShortPathControlsConjugate
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace
/-- The entire rescaled vector companion at a sample approaching any nonzero
true axial singular point converges to the moving vector value on the
exact axis point. All three components track the same original material
sample on the same filter. -/
theorem every_original_sample_at_a_nonzero_true_axial_singularity_tracks_the_exact_vector_conjugate_on_the_axis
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
    (t:ℝ)(tn:t≠0)(sing:t • m∈S)(q w:ℕ→s.carrier)
    (cv:Tendsto (fun i=>a i • coordinateToEuclidean (s.position (q i))) (l:Filter ℕ) (𝓝 (t • m)))
    (exactAxis:∀i,a i • coordinateToEuclidean (s.position (w i))=t • m):
    Tendsto (fun i=>dist (a i • coordinateToEuclidean (Y (q i))) (a i • coordinateToEuclidean (Y (w i)))) (l:Filter ℕ) (𝓝 0):=by
  let z:=t • m
  have lev:inner ℝ z m=t:=by dsimp [z];rw [real_inner_smul_left,real_inner_self_eq_norm_sq,flat.1,one_pow,mul_one]
  have nonzero:z≠0:=fun eq=>tn (by rw [←lev,eq,inner_zero_left])
  have ft:IsFlatBlowdownPlane A m t:=lev ▸ (conf z sing).2
  have uniq:∀x∈S,inner ℝ x m=t→x=z:=by intro x pin eq;simpa only [eq] using (conf x pin).1
  have reach:=every_sample_at_a_flat_axial_singularity_is_shortly_joined_to_the_exact_physical_axis_point
    s normal horizontal vertical finer shr A regular hits outside axis t tn (blow z sing) ft uniq
  let X:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
  let W:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (Y p)
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  let d:=min (ε/2) (‖z‖/4)
  have nz:0<‖z‖:=norm_pos_iff.mpr nonzero
  have dp:0<d:=lt_min (by positivity) (by positivity)
  have dε:d<ε:=(min_le_left _ _).trans_lt (half_lt_self ep)
  have away:2*d<‖z‖:=by linarith only [min_le_right (ε/2) (‖z‖/4),nz]
  have speed:=scaled_original_end_companion_short_path_control_near_nonzero_point s ck Y
    (fun p u off dx=>let dd:=law p u off dx;⟨dd.1,fun v=>(dd.2 v).2.le⟩) (shr.mono_left finer) z away
  obtain ⟨r,rp,paths⟩:=reach d dp
  filter_upwards [speed,paths,cv.eventually (ball_mem_nhds z (lt_min rp dp))] with i control join near
  obtain ⟨w',ax,short⟩:=join (q i) (ball_subset_ball (min_le_left _ _) near)
  have inj:Injective (X i):=(Homeomorph.smulOfNeZero (a i) (A.positive i).ne').injective.comp
    (surfaceCartesianEquiv.symm.injective.comp s.closedEmbedding.injective)
  have same:w'=w i:=inj (ax.trans (exactAxis i).symm)
  have est:=control (q i) w' d (mem_ball.mp (ball_subset_ball (min_le_right _ _) near)).le le_rfl short
  rw [same,dist_comm] at est
  rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg]
  exact est.trans_lt dε
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_original_sample_at_a_nonzero_true_axial_singularity_tracks_the_exact_vector_conjugate_on_the_axis

