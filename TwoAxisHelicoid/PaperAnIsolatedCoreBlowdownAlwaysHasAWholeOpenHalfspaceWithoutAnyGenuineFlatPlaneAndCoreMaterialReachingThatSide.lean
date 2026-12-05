import TwoAxisHelicoid.PaperAnyPositiveFlatLevelOfAnIsolatedUnmarkedBlowdownConfinesAllBoundedOriginalCoreComponentsBelowEveryPositiveHeight
import TwoAxisHelicoid.PaperTheActualDistinguishedCoreBallOfEveryUnmarkedBlowdownReachesOffItsCentralPlaneUnlessTheEquatorialAnnulusContainsASingularity
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace

/-- In each isolated-core blowdown, one can orient its genuine central plane so that
the entire positive half-space has no genuine flat plane and the distinguished
material component itself reaches a strictly positive limiting height. -/
theorem every_isolated_original_blowdown_has_an_orientation_with_no_positive_flat_height_and_a_positive_actual_core_limit
    (s:PaperSurface) 
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    (shrinks:Tendsto a atTop (𝓝 0)) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular:∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ x∈L,∀ V∈𝓝 x,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ x∉L,∃ V∈𝓝 x,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)

    (core:s.carrier)(isolated:∀z∈S,z=0){n:E3}(central:IsFlatBlowdownPlane A n 0):
    let X:=coordinateToEuclidean ∘ s.position
    let Y:=fun i (q:s.carrier)=>a i • X q
    ∃m:E3,(m=n ∨ m= -n) ∧ IsFlatBlowdownPlane A m 0 ∧
      (∀c>0,¬IsFlatBlowdownPlane A m c) ∧
      ∃x∈L\S,‖x‖≤4 ∧ 0< inner ℝ x m ∧ ∃p:ℕ→s.carrier,
        (∀ᶠ i in (l:Filter ℕ),p i∈connectedComponentIn ((Y i) ⁻¹' ball 0 4) core) ∧
        Tendsto (fun i=>Y i (p i)) (l:Filter ℕ) (𝓝 x):=by
  intro X Y
  obtain ⟨x,xl,b,p,member,cv,opt⟩:=the_distinguished_core_component_of_every_original_blowdown_has_an_off_plane_limit_or_an_equatorial_singularity s core finer shrinks A regular hits outside central
  have off:inner ℝ x n≠0:=opt.resolve_right (by rintro ⟨xs,lo,_⟩;rw [isolated x xs,norm_zero] at lo;norm_num at lo)
  have xr:x∈L\S:=⟨xl,fun xs=>off (by rw [isolated x xs,inner_zero_left])⟩
  have pack(m:E3)(fc:IsFlatBlowdownPlane A m 0)(pos:0< inner ℝ x m):
      (∀c>0,¬IsFlatBlowdownPlane A m c) ∧ ∃y∈L\S,‖y‖≤4 ∧ 0< inner ℝ y m ∧ ∃q:ℕ→s.carrier,
        (∀ᶠ i in (l:Filter ℕ),q i∈connectedComponentIn ((Y i) ⁻¹' ball 0 4) core) ∧
        Tendsto (fun i=>Y i (q i)) (l:Filter ℕ) (𝓝 y):=by
    refine ⟨?_,x,xr,b,pos,p,member,cv⟩
    intro c cp flat
    have bound:=a_positive_flat_level_of_an_isolated_original_blowdown_pins_every_distinguished_bounded_component_below_every_positive_height
      s finer shrinks A blowup regular hits outside core isolated fc cp flat 4 _ (half_pos pos)
    have lim:=(cv.inner (𝕜:=ℝ) (tendsto_const_nhds (x:=m)))
    have near:=lim.eventually_const_lt (half_lt_self pos)
    obtain ⟨i,⟨hi,low⟩,inside⟩:=((near.and bound).and member).exists
    exact (hi.not_ge (low _ inside).le)
  rcases lt_or_gt_of_ne off with neg|pos
  · have fc:IsFlatBlowdownPlane A (-n) 0:=by simpa only [neg_zero] using reversing_the_unit_normal_and_height_keeps_the_same_actual_blowdown_plane.mpr central
    have pp:0< inner ℝ x (-n):=by rw [inner_neg_right];linarith only [neg]
    exact ⟨-n,Or.inr rfl,fc,pack (-n) fc pp⟩
  · exact ⟨n,Or.inl rfl,central,pack n central pos⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_isolated_original_blowdown_has_an_orientation_with_no_positive_flat_height_and_a_positive_actual_core_limit
