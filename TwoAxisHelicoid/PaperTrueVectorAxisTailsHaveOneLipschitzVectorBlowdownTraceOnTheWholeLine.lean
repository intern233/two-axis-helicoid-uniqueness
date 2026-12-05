import TwoAxisHelicoid.PaperTheWholeOriginalConjugateVectorIsLipschitzOnBothTrueMaterialAxisTails
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace NNReal
/-- A unit-speed bound on the two tails, with arbitrary behavior in the
intervening compact interval, gives a single 1-Lipschitz vector trace on
the whole limiting line, on the originally specified ultrafilter. -/
theorem uniformly_rescaled_lipschitz_axis_tails_have_a_single_global_lipschitz_vector_trace
    {ι:Type*}(l:Ultrafilter ι){a:ι→ℝ}(pos:∀i,0<a i)(sh:Tendsto a (l:Filter ι) (𝓝 0))
    (Y:ℝ→E3){B C:ℝ}(cp:0<C)
    (tails:∀t u:ℝ,(B≤t ∧ B≤u) ∨ (t≤ -B ∧ u≤ -B) → dist (Y t) (Y u)≤|t-u|)
    (growth:∀t:ℝ,B≤|t| → ‖Y t‖≤C+ |t|):
    ∃V:ℝ→E3,V 0=0 ∧ LipschitzWith 1 V ∧ (∀t:ℝ,‖V t‖≤|t|) ∧
      ∀t:ℝ,Tendsto (fun i=>a i • Y (t/a i)) (l:Filter ι) (𝓝 (V t)):=by
  let Z:=fun i t=>a i • Y (t/a i)
  have small:Tendsto (fun i=>a i*B) (l:Filter ι) (𝓝 0):=by simpa only [zero_mul] using sh.mul_const B
  have far(t:ℝ)(tn:t≠0):∀ᶠ i in (l:Filter ι),B≤|t/a i|:=by
    filter_upwards [small.eventually_lt_const (abs_pos.mpr tn)] with i h
    rw [abs_div,abs_of_pos (pos i),le_div_iff₀ (pos i),mul_comm];exact h.le
  have normBound(t:ℝ)(tn:t≠0):∀ᶠ i in (l:Filter ι),‖Z i t‖≤a i*C+ |t|:=by
    filter_upwards [far t tn] with i f
    dsimp only [Z];rw [norm_smul,Real.norm_of_nonneg (pos i).le]
    have est:=growth (t/a i) f
    rw [abs_div,abs_of_pos (pos i)] at est
    calc _≤a i*(C+ |t| /a i):=mul_le_mul_of_nonneg_left est (pos i).le
         _=a i*C+ |t|:=by field_simp [(pos i).ne']
  have atZ:Tendsto (fun i=>Z i 0) (l:Filter ι) (𝓝 0):=by
    simpa only [Z,zero_div,zero_smul] using sh.smul_const (Y 0)
  have any(t:ℝ):∃v:E3,Tendsto (fun i=>Z i t) (l:Filter ι) (𝓝 v):=by
    by_cases tz:t=0
    · subst t;exact ⟨0,atZ⟩
    have inB:∀ᶠ i in (l:Filter ι),Z i t∈closedBall 0 (C+ |t|):=by
      filter_upwards [normBound t tz,sh.eventually_lt_const zero_lt_one] with i h sm
      exact mem_closedBall_zero_iff.mpr (h.trans (add_le_add_left (mul_le_of_le_one_left cp.le sm.le) _))
    obtain ⟨v,_,reach⟩:=(isCompact_closedBall (0:E3) (C+ |t|)).ultrafilter_le_nhds' (l.map (fun i=>Z i t)) inB
    exact ⟨v,reach⟩
  choose V cv using any
  have zero:V 0=0:=tendsto_nhds_unique (cv 0) atZ
  have cap(t:ℝ):‖V t‖≤|t|:=by
    by_cases tz:t=0
    · simp [tz,zero]
    have r:Tendsto (fun i=>a i*C+ |t|) (l:Filter ι) (𝓝 |t|):=by
      simpa only [zero_mul,zero_add] using (sh.mul_const C).add_const |t|
    exact le_of_tendsto_of_tendsto (cv t).norm r (normBound t tz)
  refine ⟨V,zero,LipschitzWith.of_dist_le_mul ?_,cap,cv⟩
  intro t u
  rw [NNReal.coe_one,one_mul,Real.dist_eq]
  by_cases side:0<t ∧ 0<u ∨ t<0 ∧ u<0
  · have ev:∀ᶠ i in (l:Filter ι),dist (Z i t) (Z i u)≤|t-u|:=by
      have nt:t≠0:=by rcases side with h|h;exact h.1.ne';exact h.1.ne
      have nu:u≠0:=by rcases side with h|h;exact h.2.ne';exact h.2.ne
      filter_upwards [far t nt,far u nu] with i ht hu
      have before:(B≤t/a i ∧ B≤u/a i) ∨ (t/a i≤ -B ∧ u/a i≤ -B):=by
        rcases side with h|h
        · exact Or.inl ⟨by rwa [abs_of_pos (div_pos h.1 (pos i))] at ht,by rwa [abs_of_pos (div_pos h.2 (pos i))] at hu⟩
        · rw [abs_of_neg (div_neg_of_neg_of_pos h.1 (pos i))] at ht
          rw [abs_of_neg (div_neg_of_neg_of_pos h.2 (pos i))] at hu
          exact Or.inr ⟨by linarith,by linarith⟩
      rw [show dist (Z i t) (Z i u)=a i*dist (Y (t/a i)) (Y (u/a i)) from by dsimp [Z];rw [dist_smul₀,Real.norm_of_nonneg (pos i).le]]
      calc _≤a i* |t/a i-u/a i|:=mul_le_mul_of_nonneg_left (tails _ _ before) (pos i).le
           _=|t-u|:=by rw [←sub_div,abs_div,abs_of_pos (pos i)];field_simp [(pos i).ne']
    exact le_of_tendsto ((cv t).dist (cv u)) ev
  · have tri:=dist_triangle (V t) 0 (V u)
    rw [dist_zero_right,dist_zero_left] at tri
    have sum:|t| + |u|=|t-u|:=by
      rcases le_total t 0 with nt|nt
      · by_cases nu:0≤u
        · rw [abs_of_nonpos nt,abs_of_nonneg nu,abs_of_nonpos (by linarith:t-u≤0)];ring
        · have t0:t=0:=by by_contra neq;exact side (Or.inr ⟨lt_of_le_of_ne nt neq,lt_of_not_ge nu⟩)
          subst t;simp
      · by_cases nu:u≤0
        · rw [abs_of_nonneg nt,abs_of_nonpos nu,abs_of_nonneg (by linarith:t-u≥0)];ring
        · have t0:t=0:=by by_contra neq;exact side (Or.inl ⟨lt_of_le_of_ne nt (Ne.symm neq),lt_of_not_ge nu⟩)
          subst t;simp
    exact (tri.trans (add_le_add (cap t) (cap u))).trans_eq sum
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.uniformly_rescaled_lipschitz_axis_tails_have_a_single_global_lipschitz_vector_trace

