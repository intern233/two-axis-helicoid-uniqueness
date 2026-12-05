import TwoAxisHelicoid.PaperClippedConjugateRecordsSaturateEveryOriginalRegularLeafClosure
import TwoAxisHelicoid.PaperAClosedMarkPropagatedOnEveryTrueLeafMustMeetThePhysicalAxis
import TwoAxisHelicoid.PaperAConjugateRescaledFasterThanSpaceVanishesAtEveryNonzeroTrueAxialSingularity
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace
/-- A normalized radial growth record must reach the true axis at the
same nonzero value. Its inner linear bound rules out the origin, and
the original axis access and single-sheet estimates rule out every
other point on that axis. -/
theorem no_superlinear_record_in_any_direction_survives_the_full_true_singular_axis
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
    (zero:(0:E3)∈S)(planes:∃n:E3,‖n‖=1 ∧ ∀x∈P\S,∃c:ℝ,{z:E3|inner ℝ n z=c}⊆closure (A.leaf x))
    (entire:∀t:ℝ,t • m∈S)(v:E3)(F:s.carrier→ℝ){D:ℝ}(eq:∀p,D≤‖coordinateToEuclidean (s.position p)‖ → F p=inner ℝ v (coordinateToEuclidean (Y p)))
    {b:ℕ→ℝ}(fast:Tendsto b (l:Filter ℕ) (𝓝 0))
    (innerBound:∀i p,‖a i • coordinateToEuclidean (s.position p)‖≤1 →
      |b i*(a i*F p)|≤2*(a i+‖a i • coordinateToEuclidean (s.position p)‖))
    {x:E3}(q:ℕ→s.carrier)(cv:Tendsto (fun i=>a i • coordinateToEuclidean (s.position (q i))) (l:Filter ℕ) (𝓝 x))
    (mark:Tendsto (fun i=>b i*(a i*F (q i))) (l:Filter ℕ) (𝓝 1)):False:=by
  let X:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
  let W:=fun i (p:s.carrier)=>b i*(a i*F p)
  let B:Set E3:={y|∃p:ℕ→s.carrier,Tendsto (fun i=>X i (p i)) (l:Filter ℕ) (𝓝 y) ∧
    Tendsto (fun i=>W i (p i)) (l:Filter ℕ) (𝓝 1)}
  have supp:x∈P:=by
    by_contra miss
    obtain ⟨U,near,none⟩:=outside x miss
    obtain ⟨i,hit,avoid⟩:=((cv.eventually near).and (finer none)).exists
    exact avoid (q i) hit
  obtain ⟨t,p,cp,one⟩:=a_material_mark_saturating_all_true_leaf_closures_must_meet_the_physical_axis
    finer A zero regular hits outside flat (fun z sz=>(conf z sz).1) planes
    (B:=B) ⟨x,⟨q,cv,mark⟩,supp⟩ (fun y yr orig=>all_clipped_faster_original_companion_labels_saturate_every_regular_leaf_closure
      s finer (shr.mono_left finer) fast A zero regular hits outside ck Y R law v F eq yr 1 orig)
  have vanish:Tendsto (fun i=>W i (p i)) (l:Filter ℕ) (𝓝 0):=by
    by_cases isZero:t=0
    · have atZ:Tendsto (fun i=>X i (p i)) (l:Filter ℕ) (𝓝 0):=by simpa only [isZero,zero_smul] using cp
      have normZ:Tendsto (fun i=>‖X i (p i)‖) (l:Filter ℕ) (𝓝 0):=by simpa only [norm_zero] using atZ.norm
      apply squeeze_zero_norm' _ (show Tendsto (fun i=>2*(a i+‖X i (p i)‖)) (l:Filter ℕ) (𝓝 0) from by
        simpa only [zero_add,mul_zero] using ((shr.mono_left finer).add normZ).const_mul 2)
      filter_upwards [normZ.eventually_lt_const zero_lt_one] with i small
      exact innerBound i (p i) small.le
    · have raw:=a_faster_original_vector_companion_has_zero_limit_at_every_nonzero_true_axial_singularity
        s ck Y R law normal horizontal vertical finer shr A blow regular hits outside axis flat conf fast t isZero (entire t) p cp
      have nz:t • m≠0:=by intro e;have nn:=congrArg norm e;rw [norm_smul,flat.1,mul_one,norm_zero,Real.norm_eq_abs,abs_eq_zero] at nn;exact isZero nn
      have agree:=original_observations_agree_beyond_a_ball_at_every_nonzero_shrinking_limit
        (coordinateToEuclidean ∘ s.position) eq A.positive (shr.mono_left finer) nz cp
      have projected:=((innerSL ℝ v).continuous.tendsto 0).comp raw
      have full:Tendsto (fun i=>b i*inner ℝ v (a i • coordinateToEuclidean (Y (p i)))) (l:Filter ℕ) (𝓝 0):=by
        simpa only [Function.comp_def,innerSL_apply_apply,inner_zero_right,real_inner_smul_right] using projected
      apply full.congr'
      filter_upwards [agree] with i h
      change b i*inner ℝ v (a i • coordinateToEuclidean (Y (p i)))=b i*(a i*F (p i))
      rw [h,real_inner_smul_right]
  exact one_ne_zero (tendsto_nhds_unique one vanish)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.no_superlinear_record_in_any_direction_survives_the_full_true_singular_axis

