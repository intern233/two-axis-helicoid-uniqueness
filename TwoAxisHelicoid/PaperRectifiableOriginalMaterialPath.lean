import Mathlib.Topology.EMetricSpace.VariationOnFromTo
import Mathlib.Topology.UnitInterval
import TwoAxisHelicoid.PaperLipschitzPathClock
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology unitInterval NNReal ENNReal
/-- A genuinely rectifiable continuous curve admits a Lipschitz traversal
with the SAME entire trace, original initial point, and total physical
length as Lipschitz constant. -/
theorem rectifiable_material_path_lipschitz_trace {Y E:Type*} [TopologicalSpace Y] [MetricSpace E]
    {Z:Y→E} (emb:IsEmbedding Z) (γ:C(unitInterval,Y)) (B:ℝ≥0)
    (length:eVariationOn (Z ∘ γ) univ≤(B:ℝ≥0∞)):
    ∃f:C(unitInterval,Y),f 0=γ 0 ∧ range f=range γ ∧ LipschitzWith B (Z ∘ f):=by
  let g:=Z ∘ γ
  have cg:Continuous g:=emb.continuous.comp γ.continuous
  have fin:BoundedVariationOn g univ:=ne_top_of_le_ne_top ENNReal.coe_ne_top length
  let h:=variationOnFromTo g univ 0
  have cc:Continuous h:=continuous_iff_continuousAt.mpr fun t=>(fin.continuousAt_variationOnFromTo_iff 0 t).mpr cg.continuousAt
  have zero:h 0=0:=variationOnFromTo.self _ _ _
  have pos(t:unitInterval):0≤h t:=variationOnFromTo.nonneg_of_le g univ (show (0:unitInterval)≤t from t.2.1)
  have mono:Monotone h:=by
    intro s t st
    have eq:h t-h s=variationOnFromTo g univ s t:=variationOnFromTo.sub_right fin.locallyBoundedVariationOn (mem_univ 0) (mem_univ t) (mem_univ s)
    exact sub_nonneg.mp (eq ▸ variationOnFromTo.nonneg_of_le _ _ st)
  have bd(s t:unitInterval):dist (g s) (g t)≤|h s-h t|:=by
    wlog st:s≤t generalizing s t
    · simpa only [dist_comm (g t),abs_sub_comm (h t)] using this t s (le_of_not_ge st)
    have eq:h t-h s=variationOnFromTo g univ s t:=variationOnFromTo.sub_right fin.locallyBoundedVariationOn (mem_univ 0) (mem_univ t) (mem_univ s)
    rw [abs_of_nonpos (sub_nonpos.mpr (mono st)),neg_sub,eq,variationOnFromTo.eq_of_le _ _ st]
    exact (fin.mono inter_subset_left).dist_le ⟨mem_univ _,le_rfl,st⟩ ⟨mem_univ _,st,le_rfl⟩
  have endbd:h 1≤B:=by
    have one: Icc (0:unitInterval) 1=univ:=Set.eq_univ_of_forall (fun t=>⟨t.2.1,t.2.2⟩)
    change variationOnFromTo g univ 0 1≤_
    rw [variationOnFromTo.eq_of_le _ _ (show (0:unitInterval)≤1 from zero_le_one),one,inter_self]
    exact (ENNReal.toReal_mono ENNReal.coe_ne_top length).trans_eq (by simp)
  have fit(t:unitInterval):0≤h t ∧ h t≤h 1:=⟨pos t,mono t.2.2⟩
  have pick(t:unitInterval):∃s:unitInterval,h s=h 1*(t:ℝ):=by
    apply intermediate_value_univ 0 1 cc
    rw [zero]
    exact ⟨mul_nonneg (pos 1) t.2.1,(mul_le_mul_of_nonneg_left t.2.2 (pos 1)).trans_eq (mul_one _)⟩
  choose s hs using pick
  have lip:LipschitzWith B (g ∘ s):=by
    apply LipschitzWith.of_dist_le_mul
    intro t v
    change dist (g (s t)) (g (s v))≤(B:ℝ)*dist (t:ℝ) (v:ℝ)
    have d:=bd (s t) (s v)
    rw [hs,hs,←mul_sub,abs_mul,abs_of_nonneg (pos 1),←Real.dist_eq] at d
    exact d.trans (mul_le_mul_of_nonneg_right endbd dist_nonneg)
  let f:C(unitInterval,Y):=⟨γ ∘ s,emb.continuous_iff.mpr lip.continuous⟩
  have ident(t v:unitInterval)(eq:h (s t)=h v):f t=γ v:=by
    apply emb.injective
    change g (s t)=g v
    exact dist_le_zero.mp (by simpa only [eq,sub_self,abs_zero] using bd (s t) v)
  refine ⟨f,ident 0 0 (by rw [hs,zero];simp),Set.Subset.antisymm (show range (γ ∘ s)⊆range γ from range_comp_subset_range s γ) ?_,lip⟩
  rintro _ ⟨t,rfl⟩
  by_cases z:h 1=0
  · refine ⟨0,ident 0 t ?_⟩
    rw [hs,z,zero_mul]
    exact le_antisymm (pos t) (z ▸ (fit t).2)
  · let v:unitInterval:=⟨h t/h 1,div_nonneg (pos t) (pos 1),(div_le_one ((pos 1).lt_of_ne' z)).mpr (fit t).2⟩
    refine ⟨v,ident v t ?_⟩
    rw [hs]
    change h 1*(h t/h 1)=h t
    field_simp
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.rectifiable_material_path_lipschitz_trace
