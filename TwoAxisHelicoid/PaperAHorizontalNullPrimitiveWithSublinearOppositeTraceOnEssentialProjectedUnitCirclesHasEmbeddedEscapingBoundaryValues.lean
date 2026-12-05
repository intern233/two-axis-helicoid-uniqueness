import TwoAxisHelicoid.PaperSublinearOscillationOfAHolomorphicNullPrimitiveOnCofinalSeparatingBoundariesForcesItsEntireNormalizedValuesToVanish
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Complex Function
open scoped Topology ComplexConjugate

/-- On an enclosing exact projected circle, a vanishing chord-Lipschitz bound
on the opposite horizontal null primitive makes the dominant primitive
injective and forces uniform escape of the entire trace. -/
theorem a_round_physical_horizontal_projection_with_vanishing_opposite_primitive_chord_slopes_has_embedded_escaping_dominant_primitive_traces
    {ι:Type*}{l:Filter ι}{R:ℝ}(pr:0<R)(H K:ℂ→ℂ)
    (hH:ContinuousOn H {z:ℂ|0<‖z‖ ∧ ‖z‖<R})(hK:AnalyticOnNhd ℂ K {z:ℂ|0<‖z‖ ∧ ‖z‖<R})
    (U:ι→Set ℂ)(op:∀i,IsOpen (U i))(owns:∀i,(0:ℂ)∈U i)
    (sh:∀δ>0,∀ᶠ i in l,closure (U i)⊆ball 0 δ)
    (a:ι→ℝ)(pos:∀i,0<a i)(van:Tendsto a l (𝓝 0))
    (g:ι→sphere (0:ℂ) 1→ℂ)
    (loops:∀ᶠ i in l,IsEmbedding (g i) ∧ range (g i)=frontier (U i))
    (D:ι→sphere (0:ℂ) 1→ℂ)
    (round:∀ᶠ i in l,(∀t,‖D i t‖=1 ∧ a i • (H (g i t)+conj (K (g i t)))=(2:ℝ) • D i t) ∧
      ∀t v,‖D i t-D i v‖=‖(t:ℂ)-(v:ℂ)‖)
    (slopes:∀ε>0,∀ᶠ i in l,∀t v,a i*‖K (g i t)-K (g i v)‖≤ε*‖(t:ℂ)-(v:ℂ)‖):
    (∀ᶠ i in l,IsEmbedding (H ∘ g i)) ∧ (∀B:ℝ,∀ᶠ i in l,∀z∈frontier (U i),B<‖H z‖):=by
  let C:=sphere (0:ℂ) 1
  have osc:∀ε>0,∀ᶠ i in l,∀z∈frontier (U i),∀w∈frontier (U i),a i*‖K z-K w‖<ε:=by
    intro ε ep
    filter_upwards [loops,slopes (ε/4) (by positivity)] with i loop lip z hz w hw
    rw [←loop.2] at hz hw
    obtain ⟨t,rfl⟩:=hz
    obtain ⟨v,rfl⟩:=hw
    have bd:‖(t:ℂ)-(v:ℂ)‖≤2:=by
      have ht:=mem_sphere_zero_iff_norm.mp t.property
      have hv:=mem_sphere_zero_iff_norm.mp v.property
      linarith [norm_sub_le (t:ℂ) (v:ℂ)]
    nlinarith [lip t v,mul_le_mul_of_nonneg_left bd (by positivity : 0≤ε/4)]
  have scaled:=small_scaled_oscillation_of_a_single_valued_holomorphic_primitive_on_shrinking_separating_boundaries_forces_uniform_scaled_vanishing pr K hK U op owns sh a (fun i=>(pos i).le) van osc
  constructor
  · filter_upwards [loops,round,slopes 1 zero_lt_one,sh R pr] with i loop exactProj slope tiny
    have cont:Continuous (H ∘ g i):=hH.comp_continuous loop.1.continuous (fun t=>by
      have fr:g i t∈frontier (U i):=loop.2 ▸ mem_range_self t
      exact ⟨norm_pos_iff.mpr (fun e=>fr.2 ((op i).interior_eq.symm ▸ (e ▸ owns i))),
        mem_ball_zero_iff.mp (tiny (frontier_subset_closure fr))⟩)
    apply (cont.isClosedEmbedding ?_).isEmbedding
    intro t v eq
    change H (g i t)=H (g i v) at eq
    have diff:=congrArg₂ HSub.hSub (exactProj.1 t).2 (exactProj.1 v).2
    rw [←smul_sub,←smul_sub,eq,add_sub_add_left_eq_sub,←map_sub] at diff
    have distance:=congrArg norm diff
    simp only [norm_smul,Real.norm_of_nonneg (pos i).le,Complex.norm_conj,Real.norm_of_nonneg (by norm_num : 0≤(2:ℝ)),exactProj.2] at distance
    have zero:‖(t:ℂ)-(v:ℂ)‖=0:=by linarith [slope t v,norm_nonneg ((t:ℂ)-(v:ℂ))]
    exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp zero))
  · intro B
    have tiny:∀ᶠ i in l,a i*B<1:=(van.mul_const B).eventually_lt_const (by simp)
    filter_upwards [loops,round,scaled 1 zero_lt_one,tiny] with i loop good small bd z hz
    obtain ⟨t,rt⟩:=loop.2.symm ▸ hz
    have point:=congrArg norm (good.1 t).2
    rw [norm_smul,Real.norm_of_nonneg (pos i).le,norm_smul,Real.norm_of_nonneg (by norm_num : 0≤(2:ℝ)),(good.1 t).1,mul_one,rt] at point
    have upper:=mul_le_mul_of_nonneg_left (norm_add_le (H z) (conj (K z))) (pos i).le
    rw [Complex.norm_conj,mul_add] at upper
    by_contra! neg
    linarith [small z hz,mul_le_mul_of_nonneg_left neg (pos i).le]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_round_physical_horizontal_projection_with_vanishing_opposite_primitive_chord_slopes_has_embedded_escaping_dominant_primitive_traces
