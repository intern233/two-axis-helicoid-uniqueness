import TwoAxisHelicoid.PaperRawLogSheetsSmoothWithHeightDerivative
import TwoAxisHelicoid.PaperRealizedConeLogLevels
import TwoAxisHelicoid.PaperRawLowLeafHeightOscillation

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- At every sufficiently low point of the actual positive leaf there
is a full unit logarithmic graph whose smooth height has arbitrarily
small relative derivative *on the entire disk*. -/
theorem raw_original_axis_uniform_differentiable_unit_log_sheets
    (s:PaperSurface) (horizontal:∀ t:ℝ, (![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀ t:ℝ, (![0,0,t]:Fin 3→ℝ)∈range s.position)
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    (shrinks:Tendsto a atTop (𝓝 0)) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L) (iso:S⊆{0})
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular:∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ x∈L,∀ V∈𝓝 x,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ x∉L,∃ V∈𝓝 x,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    (N:s.carrier→E3) (nc:Continuous N) (unit:∀ q,‖N q‖=1)
    (orth:∀ q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    (m:E3) (axis:m=e1 ∨ m=e3) (flat:IsFlatBlowdownPlane A m 0)
    {C R₀:ℝ}(cp:0<C)(quad:∀q:s.carrier,R₀≤‖coordinateToEuclidean (s.position q)‖→
      ‖coordinateToEuclidean (s.position q)‖*surfaceCurvatureScale s.position q≤C)
    (P:E3→L[ℝ]ℂ)(np:∀v,‖P v‖≤‖v‖)(split:∀v,‖v‖≤‖P v‖+|inner ℝ v m|)
    (ker:∀v,P v=0 ↔ v∈range (fun t:ℝ=>t • m)){κ:ℝ}(kp:0<κ):
    ∃δ:ℝ,0<δ ∧ ∀y∈A.leaf m,inner ℝ y m<δ*‖P y‖ →
      ∃(F:ℂ→E3)(H:ℂ→ℝ),Continuous F ∧ F 0=y ∧ (∀z,F z∈A.leaf m ∧ H z=inner ℝ (F z) m ∧ 0<H z) ∧
        ∀z∈ball (0:ℂ) 1,P (F z)=Complex.exp z*P y ∧ ContDiffAt ℝ ∞ F z ∧ ContDiffAt ℝ ∞ H z ∧
          ∀v:ℂ,‖fderiv ℝ H z v‖≤κ*H z*‖v‖:=by
  obtain ⟨θ,θp,deriv⟩:=raw_normal_original_axis_log_sheets_smooth_with_small_height_derivative s horizontal vertical
    finer shrinks A iso blowup regular hits outside N nc unit orth m axis flat cp quad kp
  obtain ⟨η,ep,small⟩:=raw_normal_original_axis_low_log_graph_small_height_variation s horizontal vertical
    finer shrinks A iso blowup regular hits outside N nc unit orth m axis flat cp quad P np split ker (ε:=1) zero_lt_one
  obtain ⟨q,qp,th⟩:=logarithmic_disk_global_low_threshold 1 2 θ⁻¹ (by norm_num) (inv_pos.mpr θp)
  obtain ⟨j,retract⟩:=continuous_closed_unit_disk_retraction
  obtain ⟨_,_,side,_,_,_,_,_,_⟩:=isolated_origin_normal_original_axis_determines_invariant_nonflat_single_leaf
    s horizontal vertical finer shrinks A iso blowup regular hits outside N nc unit orth m axis flat
  refine ⟨min q η,lt_min qp ep,?_⟩
  intro y yl low
  have loq:=low.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _))
  have loη:=low.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _))
  obtain ⟨f,f0,spec⟩:=small y yl loη
  have pn:P y≠0:=by intro e;rw [e,norm_zero,mul_zero] at low;exact lt_asymm low (side y yl).1
  have all:=th f P (fun v=>inner ℝ v m) y loq np (fun z=>⟨(spec z).2.1,by linarith [(abs_lt.mp (spec z).2.2).2]⟩)
  let T:=innerSL ℝ m
  have act(v:E3):T v=inner ℝ v m:=by change inner ℝ m v=inner ℝ v m;exact real_inner_comm _ _
  let F:= f ∘ j
  let H:=T ∘ F
  have cf:Continuous F:=f.continuous.comp j.continuous
  have member(z:ℂ):F z∈A.leaf m:=(spec (j z)).1
  have pr(z:ℂ)(hz:z∈ball 0 1):P (F z)=Complex.exp z*P y:=by
    change P (f (j z))=_
    rw [(spec (j z)).2.1,retract z (ball_subset_closedBall hz)]
  have lolo(z:ℂ):inner ℝ (F z) m<θ*‖F z‖:=by
    have pos:0<θ⁻¹*inner ℝ (F z) m:=mul_pos (inv_pos.mpr θp) (side _ (member z)).1
    have b:2*θ⁻¹*inner ℝ (F z) m≤‖F z‖:=all (j z)
    have lt:θ⁻¹*inner ℝ (F z) m<‖F z‖:=by linarith
    have hh:=mul_lt_mul_of_pos_left lt θp
    simpa only [←mul_assoc,mul_inv_cancel₀ θp.ne',one_mul] using hh
  obtain ⟨_,_,_,_,_,d⟩:=deriv P np split F cf member _ isOpen_ball (P y) pn (fun z hz=>⟨lolo z,pr z hz⟩)
  refine ⟨F,H,cf,?_,fun z=>⟨member z,act _,by change 0<T (F z);rw [act];exact (side _ (member z)).1⟩,?_⟩
  · change f (j 0)=y
    rw [show j 0=⟨0,by simp⟩ from Subtype.ext (retract _ (by simp)),f0]
  · intro z hz
    obtain ⟨_,_,_,sf,_,dh⟩:=d z hz
    refine ⟨pr z hz,sf,T.contDiff.contDiffAt.comp z sf,?_⟩
    intro v
    have ht:=T.hasFDerivAt.comp z (sf.differentiableAt (by simp)).hasFDerivAt
    change ‖fderiv ℝ (T ∘ F) z v‖≤κ*T (F z)*‖v‖
    rw [ht.fderiv,ContinuousLinearMap.comp_apply,Real.norm_eq_abs,act,act]
    exact (dh v).2
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_original_axis_uniform_differentiable_unit_log_sheets
