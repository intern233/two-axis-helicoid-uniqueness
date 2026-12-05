import TwoAxisHelicoid.PaperPersistentMultiplicityAtAlmostEveryHeightGivesASharpLowerBoundOnTheAverageNumberOfGenuineCrossingsAlongEveryCofinalSequenceOfCompactPhysicalObservationSets
import Mathlib.Topology.EMetricSpace.BoundedVariation
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric MeasureTheory
open scoped Topology ENNReal
def physicalHeightClippedToWindow (l u t:ℝ):ℝ:=max l (min u t)
theorem the_true_vertical_range_of_any_compact_parameter_arc_inside_a_fixed_window_is_bounded_by_the_actual_variation_of_its_clipped_height
    (f:ℝ→ℝ)(K:Set ℝ)(ck:IsCompact K)(cf:ContinuousOn f K)(l u:ℝ):
    (volume.restrict (Ioo l u)) (f '' K)≤eVariationOn (physicalHeightClippedToWindow l u ∘ f) K:=by
  by_cases ev:K.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp ev];simp
  let g:=physicalHeightClippedToWindow l u ∘ f
  have cg:ContinuousOn g K:=continuousOn_const.sup (continuousOn_const.inf cf)
  obtain ⟨p,hp,lo⟩:=ck.exists_isMinOn ev cg
  obtain ⟨q,hq,hi⟩:=ck.exists_isMaxOn ev cg
  have inc:(f '' K)∩Ioo l u⊆Icc (g p) (g q):=by
    rintro c ⟨⟨s,sk,rfl⟩,w⟩
    have id:g s=f s:=by change max l (min u (f s))=f s;rw [min_eq_right w.2.le,max_eq_right w.1.le]
    exact id ▸ ⟨lo sk,hi sk⟩
  have good:g p≤g q:=lo hq
  calc
    _=volume ((f '' K)∩Ioo l u):=Measure.restrict_apply (ck.image_of_continuousOn cf).isClosed.measurableSet
    _≤volume (Icc (g p) (g q)):=measure_mono inc
    _=ENNReal.ofReal (g q-g p):=Real.volume_Icc
    _=edist (g q) (g p):=by rw [edist_dist,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr good)]
    _≤_:=eVariationOn.edist_le g hq hp
theorem every_point_between_the_end_values_of_a_finite_real_mesh_lies_in_an_actual_closed_mesh_interval
    (a:ℕ→ℝ)(n:ℕ)(pos:0<n)(x:ℝ)(start:a 0≤x)(last:x≤a n):
    ∃i:Fin n,x∈Icc (a i) (a (i.val+1)):=by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases prev:a n≤x
    · exact ⟨⟨n,Nat.lt_succ_self _⟩,prev,last⟩
    · have pn:0<n:=by
        by_contra! no
        have eq:n=0:=by omega
        exact prev (eq ▸ start)
      obtain ⟨i,hit⟩:=ih pn (le_of_not_ge prev)
      exact ⟨⟨i.val,i.isLt.trans (Nat.lt_succ_self _)⟩,hit⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_true_vertical_range_of_any_compact_parameter_arc_inside_a_fixed_window_is_bounded_by_the_actual_variation_of_its_clipped_height
