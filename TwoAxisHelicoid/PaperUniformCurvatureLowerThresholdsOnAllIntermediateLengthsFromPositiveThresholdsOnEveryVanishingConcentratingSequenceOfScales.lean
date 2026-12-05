import TwoAxisHelicoid.PaperOnTheOriginalUltrafilterShrinkingHeightOfOneWholeActualAnnularMaterialComponentSelectsOneRegularHeightMarkWithAUniformNeighborhoodOfVanishingComponentOscillation
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric
open scoped Topology

theorem eventual_positive_tests_on_every_approaching_concentrating_sequence_give_one_common_positive_threshold_for_every_nearby_material_test_with_sufficient_concentration
    {V:Type*}(base:V)(l:Ultrafilter ℕ)(finer:(l:Filter ℕ)≤atTop)(d c:ℕ→V→ℝ)(nonneg:∀i v,0≤d i v)(P:ℕ→V→ℝ→Prop)
    (lower:∀i v {e f:ℝ},e≤f→P i v f→P i v e)
    (test:∀v:ℕ→V,Tendsto (fun i=>d i (v i)) (l:Filter ℕ) (𝓝 0)→
      Tendsto (fun i=>c i (v i)) (l:Filter ℕ) atTop→∃ε>0,∀ᶠ i in (l:Filter ℕ),P i (v i) ε):
    ∃M>0,∃ρ>0,∃ε>0,∀ᶠ i in (l:Filter ℕ),∀v:V,d i v<ρ→M<c i v→P i v ε := by
  classical
  by_contra fail
  let N:=fun k:ℕ=>(k:ℝ)+1
  let e:=fun k:ℕ=>1/N k
  have np(k:ℕ):0<N k:=by dsimp only [N];positivity
  have ep(k:ℕ):0<e k:=one_div_pos.mpr (np k)
  have ez:Tendsto e atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  let B:=fun (k i:ℕ)(v:V)=>d i v<e k ∧ N k<c i v ∧ ¬P i v (e k)
  have bad(k:ℕ):∀ᶠ i in (l:Filter ℕ),∃v,B k i v:=by
    have no:¬∀ᶠ i in (l:Filter ℕ),∀v:V,d i v<e k→N k<c i v→P i v (e k):=fun yes=>fail ⟨N k,np k,e k,ep k,e k,ep k,yes⟩
    filter_upwards [Ultrafilter.eventually_not.mpr no] with i f
    push Not at f
    exact f
  obtain ⟨j,jg,yes⟩:=diverging_diagonal_of_eventually_each finer (fun k i=>∃v,B k i v) bad
  let v:=fun i=>if ex:∃v,B (j i) i v then ex.choose else base
  have vk:∀ᶠ i in (l:Filter ℕ),B (j i) i (v i):=yes.mono (fun i ex=>by simpa only [v,dite_eq_left ex] using ex.choose_spec)
  have dz:Tendsto (fun i=>d i (v i)) (l:Filter ℕ) (𝓝 0):=squeeze_zero' (Eventually.of_forall fun i=>nonneg i (v i)) (vk.mono fun i h=>h.1.le) (ez.comp jg)
  have grow:Tendsto (fun i=>c i (v i)) (l:Filter ℕ) atTop:=by
    apply tendsto_atTop_mono' (l:=(l:Filter ℕ)) _ (tendsto_natCast_atTop_atTop.comp jg)
    filter_upwards [vk] with i H
    change (j i:ℝ)≤c i (v i)
    have bigger:(j i:ℝ)+1<c i (v i):=H.2.1
    linarith
  obtain ⟨δ,dp,good⟩:=test v dz grow
  obtain ⟨i,pass,wrong,small⟩:=(good.and (vk.and ((ez.comp jg).eventually_lt_const dp))).exists
  exact wrong.2.2 (lower i (v i) small.le pass)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.eventual_positive_tests_on_every_approaching_concentrating_sequence_give_one_common_positive_threshold_for_every_nearby_material_test_with_sufficient_concentration
