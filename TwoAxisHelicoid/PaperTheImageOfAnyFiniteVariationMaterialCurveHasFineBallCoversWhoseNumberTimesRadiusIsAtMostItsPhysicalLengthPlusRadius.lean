import Mathlib.Topology.EMetricSpace.VariationOnFromTo
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology
open scoped Topology ENNReal unitInterval
/-- Partition the cumulative physical variation into equal bins. Each
nonempty bin supplies an actual point of the parametrized trace, with
one-radius error for the whole bin even without choosing arclength coordinates. -/
theorem each_finite_variation_path_has_fine_ball_covers_with_number_times_radius_at_most_length_plus_radius
    {E:Type*}[PseudoMetricSpace E](y:unitInterval→E)(finite:eVariationOn y univ≠⊤)
    {d:ℝ}(dp:0<d):
    ∃(n:ℕ)(t:Fin n→unitInterval),(n:ℝ)*d≤(eVariationOn y univ).toReal+d ∧
      ∀v:unitInterval,∃i:Fin n,dist (y v) (y (t i))<d:=by
  classical
  let L:=(eVariationOn y univ).toReal
  let V:=variationOnFromTo y univ (0:unitInterval)
  have bv:BoundedVariationOn y univ:=finite
  have lb:=bv.locallyBoundedVariationOn
  have vp(t:unitInterval):0≤V t:=variationOnFromTo.nonneg_of_le _ _ t.2.1
  have cap(t:unitInterval):V t≤L:=(le_abs_self _).trans (variationOnFromTo.abs_le_eVariationOn bv)
  have order(t u:unitInterval)(tu:t≤u):dist (y t) (y u)≤V u-V t:=by
    rw [show V u-V t=variationOnFromTo y univ t u from variationOnFromTo.sub_right lb (mem_univ _) (mem_univ _) (mem_univ _)]
    rw [variationOnFromTo.eq_of_le _ _ tu,dist_edist]
    exact ENNReal.toReal_mono (lb t u (mem_univ _) (mem_univ _))
      (eVariationOn.edist_le y (show t∈univ ∩ Icc t u from ⟨mem_univ _,le_rfl,tu⟩)
        (show u∈univ ∩ Icc t u from ⟨mem_univ _,tu,le_rfl⟩))
  let n:=⌊L/d⌋₊+1
  let k(v:unitInterval):Fin n:=⟨⌊V v/d⌋₊,Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right (cap v) dp.le))⟩
  let t(i:Fin n):unitInterval:=if h:∃v,k v=i then h.choose else 0
  have bin(v:unitInterval):k (t (k v))=k v:=by
    have h:∃w,k w=k v:=⟨v,rfl⟩
    rw [show t (k v)=h.choose from dite_eq_left h]
    exact h.choose_spec
  have low(v:unitInterval):((k v).val:ℝ)*d≤V v:=(le_div_iff₀ dp).mp (Nat.floor_le (div_nonneg (vp v) dp.le))
  have high(v:unitInterval):V v<(((k v).val:ℝ)+1)*d:=(div_lt_iff₀ dp).mp (Nat.lt_floor_add_one _)
  refine ⟨n,t,?_,?_⟩
  · have h:((⌊L/d⌋₊:ℕ):ℝ)*d≤L:=(le_div_iff₀ dp).mp (Nat.floor_le (div_nonneg ENNReal.toReal_nonneg dp.le))
    dsimp only [n]
    push_cast
    linarith
  intro v
  let w:=t (k v)
  have same:k w=k v:=bin v
  have h₀:=low w
  have h₁:=high w
  rw [same] at h₀ h₁
  refine ⟨k v,?_⟩
  rcases le_total v w with a|a
  · exact (order v w a).trans_lt (by nlinarith only [h₁,low v])
  · rw [dist_comm]
    exact (order w v a).trans_lt (by nlinarith only [h₀,high v])
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.each_finite_variation_path_has_fine_ball_covers_with_number_times_radius_at_most_length_plus_radius
