import TwoAxisHelicoid.PaperEveryTrueVectorCompanionNearAnAxialSingularityTracksTheExactOriginalAxisTrace
import TwoAxisHelicoid.PaperTheWholeOriginalConjugateVectorIsLipschitzOnBothTrueMaterialAxisTails
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace
/-- A further shrinking factor annihilates *all* components of the original
conjugate at every nonzero true axial singularity. The moving reference
on the actual ray is controlled by its intrinsic unit speed. -/
theorem a_faster_original_vector_companion_has_zero_limit_at_every_nonzero_true_axial_singularity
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
    {b:ℕ→ℝ}(fast:Tendsto b (l:Filter ℕ) (𝓝 0))
    (t:ℝ)(tn:t≠0)(sing:t • m∈S)(q:ℕ→s.carrier)
    (cv:Tendsto (fun i=>a i • coordinateToEuclidean (s.position (q i))) (l:Filter ℕ) (𝓝 (t • m))):
    Tendsto (fun i=>b i • (a i • coordinateToEuclidean (Y (q i)))) (l:Filter ℕ) (𝓝 0):=by
  have line(h:ℝ):h • m∈s.image:=by
    obtain ⟨p,hp⟩:=all_scaled_genuine_axes_contain_their_entire_physical_lines s horizontal vertical axis zero_lt_one h
    exact ⟨p,by change coordinateToEuclidean (s.position p)=h • m;simpa only [one_smul] using hp⟩
  obtain ⟨γ,_,physical,B,bp,C,cp,_,cap⟩:=entire_material_axis_conjugate_is_lipschitz_at_both_ends_and_has_linear_vector_growth
    s ck Y (fun p u off d=>let dd:=law p u off d;⟨dd.1,fun v=>(dd.2 v).2.le⟩) m flat.1 line
  let w:=fun i=>γ (t/a i)
  let W:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (Y p)
  have exactX(i:ℕ):a i • coordinateToEuclidean (s.position (w i))=t • m:=by
    dsimp only [w];rw [physical,smul_smul,show a i*(t/a i)=t from by field_simp [(A.positive i).ne']]
  have close:=every_original_sample_at_a_nonzero_true_axial_singularity_tracks_the_exact_vector_conjugate_on_the_axis
    s ck Y R law normal horizontal vertical finer shr A blow regular hits outside axis flat conf t tn sing q w cv exactX
  have small:=shr.mono_left finer
  have ab:Tendsto (fun i=>a i*B) (l:Filter ℕ) (𝓝 0):=by simpa only [zero_mul] using small.mul_const B
  have bounds:∀ᶠ i in (l:Filter ℕ),‖W i (q i)‖≤1+C+ |t|:=by
    filter_upwards [ab.eventually_lt_const (abs_pos.mpr tn),small.eventually_lt_const zero_lt_one,
      close.eventually_lt_const zero_lt_one] with i big tiny near
    have ap:=A.positive i
    have far:B≤|t/a i|:=by rw [abs_div,abs_of_pos ap,le_div_iff₀ ap];linarith only [big,show B*a i=a i*B from mul_comm _ _]
    have bound:=cap (t/a i) far
    rw [abs_div,abs_of_pos ap] at bound
    have est:‖W i (w i)‖≤C+ |t|:=by
      rw [show ‖W i (w i)‖=a i*‖coordinateToEuclidean (Y (γ (t/a i)))‖ from by
        dsimp [W,w];rw [norm_smul,Real.norm_of_nonneg ap.le]]
      calc _≤a i*(C+ |t| /a i):=mul_le_mul_of_nonneg_left bound ap.le
           _=a i*C+ |t|:=by field_simp [ap.ne']
           _≤C+ |t|:=by gcongr;exact (mul_le_of_le_one_left cp.le tiny.le)
    have tri:=dist_triangle (W i (q i)) (W i (w i)) 0
    rw [dist_zero_right,dist_zero_right] at tri
    change dist (W i (q i)) (W i (w i))<1 at near
    linarith only [tri,near,est]
  apply squeeze_zero_norm' _ (show Tendsto (fun i=>‖b i‖*(1+C+ |t|)) (l:Filter ℕ) (𝓝 0) from by
    simpa only [norm_zero,zero_mul] using fast.norm.mul_const (1+C+ |t|))
  filter_upwards [bounds] with i bound
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left bound (norm_nonneg _)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_faster_original_vector_companion_has_zero_limit_at_every_nonzero_true_axial_singularity

