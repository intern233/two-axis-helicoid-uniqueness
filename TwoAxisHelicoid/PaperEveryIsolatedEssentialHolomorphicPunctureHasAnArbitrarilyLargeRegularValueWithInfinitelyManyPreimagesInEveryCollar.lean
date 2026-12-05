import TwoAxisHelicoid.PaperOnEveryComplexLineAResidualSetHasInfiniteValenceAtAnyIsolatedEssentialSingularity
import TwoAxisHelicoid.PaperTheSignedTurningOfAHolomorphicHeightDivergesAroundEveryCofinalRegularValueOfTheOpenAnnulus
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Complex
open scoped Topology

theorem an_isolated_essential_puncture_has_arbitrarily_large_regular_real_values_repeated_at_all_depths
    {R:ℝ}(pr:0<R)(F:ℂ→ℂ)(an:AnalyticOnNhd ℂ F {z:ℂ|0<‖z‖ ∧ ‖z‖<R})
    (essential:¬MeromorphicAt F 0)(B:ℝ):
    ∃ w : ℂ, B < ‖w‖ ∧ (∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < R → F z = w → deriv F z ≠ 0) ∧
      ∀ d > 0, {z:ℂ|0<‖z‖ ∧ ‖z‖ < min R d ∧ F z=w}.Infinite:=by
  let Ω:Set ℂ:={z|0<‖z‖ ∧ ‖z‖<R}
  obtain ⟨G,gg,gd,hit⟩:=every_complex_line_has_a_residual_set_of_infinite_valence_at_an_isolated_essential_singularity pr F an essential 0 1 one_ne_zero
  have many(y:ℝ)(hy:y∈G)(d:ℝ)(hd:0<d):
      {z:ℂ|0<‖z‖ ∧ ‖z‖ < min R d ∧ F z=(y:ℂ)}.Infinite:=by simpa using hit y hy d hd
  have non:∃p∈Ω,∃q∈Ω,F p≠F q:=by
    obtain ⟨b,bg,bn⟩:=gd.exists_mem_open isOpen_Iio (show (Iio (0:ℝ)).Nonempty from nonempty_Iio)
    obtain ⟨c,cg,cp⟩:=gd.exists_mem_open isOpen_Ioi (show (Ioi (0:ℝ)).Nonempty from nonempty_Ioi)
    obtain ⟨p,hp,pt,pe⟩:=(many b bg R pr).nonempty
    obtain ⟨q,hq,qt,qe⟩:=(many c cg R pr).nonempty
    exact ⟨p,⟨hp,pt.trans_le (min_le_left _ _)⟩,q,⟨hq,qt.trans_le (min_le_left _ _)⟩,
      by rw [pe,qe]; exact fun e=>(lt_trans bn cp).ne (Complex.ofReal_injective e)⟩
  let E:=Complex.re '' (F '' {z∈Ω|deriv F z=0})
  have count:E.Countable:=(original_analytic_height_has_only_countably_many_complex_critical_values
    ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const))
    (complex_open_annulus_isPreconnected (le_refl (0:ℝ))) an non).image _
  obtain ⟨y,hy,large⟩:=(Dense.inter_of_Gδ gg count.isGδ_compl gd (count.dense_compl ℝ)).exists_mem_open isOpen_Ioi (show (Ioi B).Nonempty from nonempty_Ioi)
  refine ⟨(y:ℂ),?_,?_,many y hy.1⟩
  · rw [Complex.norm_real,Real.norm_eq_abs]
    exact lt_of_lt_of_le large (le_abs_self _)
  · intro z zp zR eq crit
    exact hy.2 ⟨F z,⟨z,⟨⟨zp,zR⟩,crit⟩,rfl⟩,by rw [eq,Complex.ofReal_re]⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.an_isolated_essential_puncture_has_arbitrarily_large_regular_real_values_repeated_at_all_depths
