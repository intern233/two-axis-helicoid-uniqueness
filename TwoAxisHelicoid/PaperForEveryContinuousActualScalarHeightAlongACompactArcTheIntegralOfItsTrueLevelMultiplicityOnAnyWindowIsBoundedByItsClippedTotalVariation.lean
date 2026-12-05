import TwoAxisHelicoid.PaperArbitrarilyFineFiniteCoversOfARealSpatialObservationSetBoundItsEntireIntegralOfHeightCrossingsByTheSumOfTheirTrueHeightOscillations
import TwoAxisHelicoid.PaperTheVerticalRangeOfEachCompactRealArcInsideAFixedPhysicalHeightWindowCostsAtMostTheActualVariationOfItsClippedHeight
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric MeasureTheory
open scoped Topology ENNReal BigOperators
/-- One-dimensional coarea in the upper-bound direction for a continuous arc, including levels at which the fiber is infinite. Finiteness of variation and smoothness are unnecessary. -/
theorem the_integral_of_actual_level_multiplicity_of_a_continuous_material_height_on_any_window_is_bounded_by_its_clipped_total_variation
    (f:ℝ→ℝ)(cf:ContinuousOn f (Icc (0:ℝ) 1))(l u:ℝ):
    ∫⁻c in Ioo l u,physicalLevelCrossingMass f (Icc (0:ℝ) 1) c≤eVariationOn (physicalHeightClippedToWindow l u ∘ f) (Icc (0:ℝ) 1):=by
  let g:=physicalHeightClippedToWindow l u ∘ f
  let k(n:ℕ):=n+1
  let t(n i:ℕ):ℝ:=(i:ℝ)/((n:ℝ)+1)
  let V(n:ℕ)(i:Fin (k n)):=Icc (t n i) (t n (i.val+1))
  let J(n:ℕ)(i:Fin (k n)):=f '' (V n i)
  let μ:=volume.restrict (Ioo l u)
  have kp(n:ℕ):0<k n:=Nat.zero_lt_succ _
  have mono(n:ℕ):Monotone (t n):=fun i j ij=>div_le_div_of_nonneg_right (by exact_mod_cast ij) (by positivity)
  have start(n:ℕ):t n 0=0:=by simp [t]
  have stop(n:ℕ):t n (k n)=1:=by simp [t,k,show ((n:ℝ)+1)≠0 by positivity]
  have sub(n:ℕ)(i:Fin (k n)):V n i⊆Icc (0:ℝ) 1:=by
    intro z hz
    exact ⟨(start n ▸ mono n (Nat.zero_le i.val)).trans hz.1,hz.2.trans (stop n ▸ mono n i.isLt)⟩
  have cover(n:ℕ)(x:ℝ)(hx:x∈Icc (0:ℝ) 1):∃i:Fin (k n),x∈V n i:=every_point_between_the_end_values_of_a_finite_real_mesh_lies_in_an_actual_closed_mesh_interval (t n) (k n) (kp n) x (start n ▸ hx.1) (stop n ▸ hx.2)
  have width(n:ℕ)(i:Fin (k n))(x:ℝ)(hx:x∈V n i)(y:ℝ)(hy:y∈V n i):dist x y≤1/((n:ℝ)+1):=by
    have eq:t n (i.val+1)-t n i=1/((n:ℝ)+1):=by dsimp only [t];push_cast;ring
    rw [Real.dist_eq,abs_le,←eq]
    constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]
  have ci(n:ℕ)(i:Fin (k n)):IsCompact (V n i):=isCompact_Icc
  have jm(n:ℕ)(i:Fin (k n)):MeasurableSet (J n i):=((ci n i).image_of_continuousOn (cf.mono (sub n i))).isClosed.measurableSet
  have lemma0:=arbitrarily_fine_finite_physical_covers_control_the_integrated_count_of_all_true_height_crossings_by_the_sum_of_the_height_ranges f (Icc (0:ℝ) 1) μ k V J cover width (fun n i _ hx=>mem_image_of_mem _ hx) jm
  apply lemma0.trans
  apply liminf_le_of_le (by isBoundedDefault)
  intro v hv
  obtain ⟨n,bd⟩:=hv.exists
  apply bd.trans
  calc (∑i:Fin (k n),μ (J n i))≤∑i:Fin (k n),eVariationOn g (V n i):=Finset.sum_le_sum (fun i _=>the_true_vertical_range_of_any_compact_parameter_arc_inside_a_fixed_window_is_bounded_by_the_actual_variation_of_its_clipped_height f _ (ci n i) (cf.mono (sub n i)) l u)
       _=∑i∈Finset.range (k n),eVariationOn g (Icc (t n i) (t n (i+1))):=Fin.sum_univ_eq_sum_range (fun i=>eVariationOn g (Icc (t n i) (t n (i+1)))) (k n)
       _=eVariationOn g (Icc (t n 0) (t n (k n))):=eVariationOn.sum' g (mono n)
       _=_:=by rw [start,stop]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_integral_of_actual_level_multiplicity_of_a_continuous_material_height_on_any_window_is_bounded_by_its_clipped_total_variation
