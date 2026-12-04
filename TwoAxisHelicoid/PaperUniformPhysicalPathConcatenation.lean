import TwoAxisHelicoid.PaperLipschitzPathClock

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology NNReal

set_option maxHeartbeats 500000 in
/-- Concatenation preserves a uniform physical Lipschitz bound as
well as the union of the two path ranges. -/
theorem physical_lipschitz_path_concatenation {E:Type*}[PseudoMetricSpace E]
    (f g:unitInterval→E){K J:ℝ≥0}(lf:LipschitzWith K f)(lg:LipschitzWith J g)(join:f 1=g 0):
    ∃h:unitInterval→E,LipschitzWith (2*(K+J)) h ∧ h 0=f 0 ∧ h 1=g 1 ∧ range h⊆range f∪range g:=by
  let p(t:unitInterval):unitInterval:=⟨min (2*(t:ℝ)) 1,le_min (by linarith [t.property.1]) zero_le_one,min_le_right _ _⟩
  let q(t:unitInterval):unitInterval:=⟨max (2*(t:ℝ)-1) 0,le_max_right _ _,max_le (by linarith [t.property.2]) zero_le_one⟩
  let h(t:unitInterval):=if (t:ℝ)≤1/2 then f (p t) else g (q t)
  have halfL(t:unitInterval)(ht:(t:ℝ)≤1/2):((p t):ℝ)=2*(t:ℝ):=min_eq_left (by linarith)
  have halfR(t:unitInterval)(ht:1/2≤(t:ℝ)):((q t):ℝ)=2*(t:ℝ)-1:=max_eq_left (by linarith)
  have bound(s t:unitInterval)(st:s≤t):dist (h s) (h t)≤((2*(K+J):ℝ≥0):ℝ)*dist s t:=by
    have d:dist s t=(t:ℝ)-(s:ℝ):=by change dist (s:ℝ) (t:ℝ)=_;rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr (show (s:ℝ)≤(t:ℝ) from st))];ring
    rw [d]
    change dist (h s) (h t)≤(2*((K:ℝ)+(J:ℝ)))*((t:ℝ)-(s:ℝ))
    by_cases ht:(t:ℝ)≤1/2
    · have hs:(s:ℝ)≤1/2:=le_trans st ht
      rw [show h s=f (p s) from ite_eq_left hs,show h t=f (p t) from ite_eq_left ht]
      have b:=lf.dist_le_mul (p s) (p t)
      change dist _ _≤(K:ℝ)*dist ((p s):ℝ) ((p t):ℝ) at b
      rw [Real.dist_eq,halfL _ hs,halfL _ ht,abs_of_nonpos (by linarith [show (s:ℝ)≤t from st])] at b
      nlinarith [mul_nonneg J.coe_nonneg (sub_nonneg.mpr (show (s:ℝ)≤t from st))]
    · by_cases hs:(s:ℝ)≤1/2
      · rw [show h s=f (p s) from ite_eq_left hs,show h t=g (q t) from ite_eq_right ht]
        have a:=lf.dist_le_mul (p s) 1
        have b:=lg.dist_le_mul 0 (q t)
        change dist _ _≤(K:ℝ)*dist ((p s):ℝ) 1 at a
        change dist _ _≤(J:ℝ)*dist 0 ((q t):ℝ) at b
        rw [Real.dist_eq,halfL _ hs,abs_of_nonpos (by linarith)] at a
        rw [Real.dist_eq,halfR _ (le_of_not_ge ht),abs_of_nonpos (by linarith [lt_of_not_ge ht])] at b
        have tr:=dist_triangle (f (p s)) (f 1) (g (q t))
        rw [join] at a tr
        nlinarith [mul_nonneg K.coe_nonneg (show 0≤2*(t:ℝ)-1 by linarith [lt_of_not_ge ht]),
          mul_nonneg J.coe_nonneg (show 0≤1-2*(s:ℝ) by linarith)]
      · rw [show h s=g (q s) from ite_eq_right hs,show h t=g (q t) from ite_eq_right ht]
        have b:=lg.dist_le_mul (q s) (q t)
        change dist _ _≤(J:ℝ)*dist ((q s):ℝ) ((q t):ℝ) at b
        rw [Real.dist_eq,halfR _ (le_of_not_ge hs),halfR _ (le_of_not_ge ht),abs_of_nonpos (by linarith [show (s:ℝ)≤t from st])] at b
        nlinarith [mul_nonneg K.coe_nonneg (sub_nonneg.mpr (show (s:ℝ)≤t from st))]
  refine ⟨h,LipschitzWith.of_dist_le_mul (fun s t=>?_ ),?_,?_,?_⟩
  · rcases le_total s t with st|ts
    · exact bound s t st
    · rw [dist_comm (h s) (h t),dist_comm s t];exact bound t s ts
  · simp [h,p]
  · have top : ¬((1:unitInterval):ℝ)≤1/2:=by norm_num
    rw [show h 1=g (q 1) from ite_eq_right top];congr 1;apply Subtype.ext;change max (2*(1:ℝ)-1) 0=1;norm_num
  · rintro _ ⟨t,rfl⟩
    dsimp only [h]
    split
    · exact Or.inl (mem_range_self _)
    · exact Or.inr (mem_range_self _)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.physical_lipschitz_path_concatenation
