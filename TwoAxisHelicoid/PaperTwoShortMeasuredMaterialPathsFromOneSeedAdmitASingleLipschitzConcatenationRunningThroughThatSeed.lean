import TwoAxisHelicoid.PaperSeparatedOriginalSamplesYieldTwoDisjointControlledIntrinsicBlowupCores
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology NNReal
/-- Concatenating two actual surface paths in equal halves doubles
the maximum physical speed. This estimate applies to any continuous
surface paths whose ambient parametrizations have the required bound. -/
theorem the_actual_concatenation_of_two_surface_paths_of_bounded_physical_speed_has_at_most_twice_that_speed
    {M:Type*}[TopologicalSpace M](X:M→E3){p q r:M}(γ:Path p q)(η:Path q r)
    {k j:ℝ≥0}{R:ℝ}(hk:(k:ℝ)≤R)(hj:(j:ℝ)≤R)(lk:LipschitzWith k (X ∘ γ))(lj:LipschitzWith j (X ∘ η)):
    ∃D:ℝ≥0,(D:ℝ)=2*R ∧ LipschitzWith D (X ∘ γ.trans η):=by
  have pos:0≤R:=k.coe_nonneg.trans hk
  let D:ℝ≥0:=⟨2*R,by positivity⟩
  refine ⟨D,rfl,LipschitzWith.of_dist_le_mul ?_⟩
  let left(u:unitInterval)(h:(u:ℝ)≤1/2):unitInterval:=⟨2*u,by constructor <;> linarith [u.property.1]⟩
  let right(u:unitInterval)(h:¬(u:ℝ)≤1/2):unitInterval:=⟨2*u-1,by constructor <;> linarith [u.property.2]⟩
  have leq(u:unitInterval)(h:(u:ℝ)≤1/2):(γ.trans η) u=γ (left u h):=by rw [Path.trans_apply,dite_eq_left h]
  have req(u:unitInterval)(h:¬(u:ℝ)≤1/2):(γ.trans η) u=η (right u h):=by rw [Path.trans_apply,dite_eq_right h]
  have ord(s t:unitInterval)(st:(s:ℝ)≤t):dist (X ((γ.trans η) s)) (X ((γ.trans η) t))≤(2*R)*(t-s):=by
    by_cases ht:(t:ℝ)≤1/2
    · have hs:=st.trans ht
      rw [leq s hs,leq t ht]
      have h:dist (left s hs) (left t ht)=2*((t:ℝ)-s):=by
        change |2*(s:ℝ)-2*(t:ℝ)|=_
        rw [abs_of_nonpos (by linarith)];ring
      calc
        _ ≤ (k:ℝ)*dist (left s hs) (left t ht):=lk.dist_le_mul _ _
        _ ≤ R*dist (left s hs) (left t ht):=mul_le_mul_of_nonneg_right hk dist_nonneg
        _ = _:=by rw [h];ring
    · by_cases hs:(s:ℝ)≤1/2
      · rw [leq s hs,req t ht]
        have h:dist (left s hs) 1=1-2*(s:ℝ):=by change |2*(s:ℝ)-1|=_;rw [abs_of_nonpos (by linarith)];ring
        have e:dist (0:unitInterval) (right t ht)=2*(t:ℝ)-1:=by change |0-(2*(t:ℝ)-1)|=_;rw [abs_of_nonpos (by linarith)];ring
        calc
          _ ≤ dist (X (γ (left s hs))) (X q)+dist (X q) (X (η (right t ht))):=dist_triangle _ _ _
          _ ≤ (k:ℝ)*dist (left s hs) 1+(j:ℝ)*dist (0:unitInterval) (right t ht):=by
            simpa only [comp_apply,Path.target,Path.source] using add_le_add (lk.dist_le_mul (left s hs) 1) (lj.dist_le_mul 0 (right t ht))
          _ ≤ R*dist (left s hs) 1+R*dist (0:unitInterval) (right t ht):=add_le_add (mul_le_mul_of_nonneg_right hk dist_nonneg) (mul_le_mul_of_nonneg_right hj dist_nonneg)
          _ = _:=by rw [h,e];ring
      · rw [req s hs,req t ht]
        have h:dist (right s hs) (right t ht)=2*((t:ℝ)-s):=by
          change |(2*(s:ℝ)-1)-(2*(t:ℝ)-1)|=_
          rw [abs_of_nonpos (by linarith)];ring
        calc
          _ ≤ (j:ℝ)*dist (right s hs) (right t ht):=lj.dist_le_mul _ _
          _ ≤ R*dist (right s hs) (right t ht):=mul_le_mul_of_nonneg_right hj dist_nonneg
          _ = _:=by rw [h];ring
  intro s t
  change dist (X ((γ.trans η) s)) (X ((γ.trans η) t))≤(2*R)*dist s t
  rcases le_total (s:ℝ) (t:ℝ) with a|a
  · simpa only [D,NNReal.coe_mk,comp_apply,show dist s t=(t:ℝ)-s from abs_of_nonpos (sub_nonpos.mpr a) |>.trans (by ring)] using ord s t a
  · rw [dist_comm (X ((γ.trans η) s)),dist_comm s t]
    simpa only [D,NNReal.coe_mk,comp_apply,show dist t s=(s:ℝ)-t from abs_of_nonpos (sub_nonpos.mpr a) |>.trans (by ring)] using ord t s a
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_actual_concatenation_of_two_surface_paths_of_bounded_physical_speed_has_at_most_twice_that_speed
