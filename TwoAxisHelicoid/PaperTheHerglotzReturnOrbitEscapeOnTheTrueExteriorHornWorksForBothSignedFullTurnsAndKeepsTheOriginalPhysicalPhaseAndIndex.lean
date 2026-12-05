import TwoAxisHelicoid.PaperAnyNormalizedHolomorphicHeightOnThePositiveExteriorHornWhoseSuccessiveTrueReturnHeightsAreStrictlyOrderedHasItsGenuineConjugateEscapeAlongTheExactReturnOrbit
import TwoAxisHelicoid.PaperAContinuousTrueMaterialInverseOfANoncriticalHorizontalHolomorphicCoordinateIsAutomaticallyHolomorphicAndItsConjugatedVersionWorksForTheOppositeOrientation
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex
open scoped Topology BigOperators
def signedMaterialHorn(B A k:ℝ):Set ℂ:=if 0<k then genuinePositiveExteriorHorn B A else (starRingEnd ℂ)⁻¹' genuinePositiveExteriorHorn B A
def signedMaterialHalfTurnColumn(B L k:ℝ)(i:ℕ):ℂ:=((B+L:ℝ):ℂ)+((k*((i:ℝ)+1/2):ℝ):ℂ)*I
theorem signedMaterialHorn_open(B A k:ℝ):IsOpen (signedMaterialHorn B A k):=by
  have p:IsOpen (genuinePositiveExteriorHorn B A):=(isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt (((Complex.continuous_re.sub continuous_const).pow 2).neg.div_const _) Complex.continuous_im)
  by_cases h:0<k
  · simpa [signedMaterialHorn,h] using p
  · simpa [signedMaterialHorn,h] using p.preimage Complex.continuous_conj
theorem signedMaterialHorn_one_turn {B A k:ℝ}(kn:k≠0){z:ℂ}(hz:z∈signedMaterialHorn B A k):z+(k:ℂ)*I∈signedMaterialHorn B A k:=by
  by_cases h:0<k
  · simp only [signedMaterialHorn,h,ite_true,genuinePositiveExteriorHorn,Set.mem_ofPred_eq] at hz ⊢
    simp [Complex.mul_re,Complex.mul_im]
    exact ⟨hz.1,by linarith [hz.2]⟩
  · have n:k<0:=lt_of_le_of_ne (le_of_not_gt h) kn
    simp only [signedMaterialHorn,h,ite_false,Set.mem_preimage,genuinePositiveExteriorHorn,Set.mem_ofPred_eq,Complex.conj_re,Complex.conj_im] at hz ⊢
    simp [Complex.mul_re,Complex.mul_im]
    exact ⟨hz.1,by linarith [hz.2]⟩
/-- The same fixed physical half-turn phase and the original natural-number indexing work for either winding direction. An unbounded starting-angle threshold only discards a finite prefix of that very same orbit. -/
theorem strict_one_turn_order_of_a_positive_holomorphic_height_on_either_signed_true_horn_forces_its_conjugate_to_escape_on_the_original_halfphase_return_index_sequence
    (F:ℂ→ℂ)(B A L k:ℝ)(ap:0<A)(lp:0<L)(kn:k≠0)
    (an:AnalyticOnNhd ℂ F (signedMaterialHorn B A k))(pos:∀z∈signedMaterialHorn B A k,0<(F z).re)
    (drop:∀z∈signedMaterialHorn B A k,(F (z+(k:ℂ)*I)).re<(F z).re):
    Tendsto (fun i=>(F (signedMaterialHalfTurnColumn B L k i)).im) atTop atTop ∨
      Tendsto (fun i=>(F (signedMaterialHalfTurnColumn B L k i)).im) atTop atBot:=by
  have positive(P:ℂ→ℂ)(T:ℝ)(tp:0<T)(a:AnalyticOnNhd ℂ P (genuinePositiveExteriorHorn B A))
      (p:∀z∈genuinePositiveExteriorHorn B A,0<(P z).re)
      (d:∀z∈genuinePositiveExteriorHorn B A,(P (z+(T:ℂ)*I)).re<(P z).re):
      Tendsto (fun i=>(P (signedMaterialHalfTurnColumn B L T i)).im) atTop atTop ∨ Tendsto (fun i=>(P (signedMaterialHalfTurnColumn B L T i)).im) atTop atBot:=by
    obtain ⟨N,q⟩:=exists_nat_gt (4*A^2/T)
    have hi:4*A^2≤T*((N:ℝ)+1/2):=by have h:= (div_lt_iff₀ tp).mp q;nlinarith
    have Lmt:=a_positive_normalized_holomorphic_height_strictly_ordered_after_each_full_turn_on_the_exterior_horn_has_its_conjugate_escape_to_one_infinity_along_the_exact_turn_orbit P B A L (T*((N:ℝ)+1/2)) T ap lp tp hi a p d
    have split(i:ℕ):actualQuadraticHornReturnColumn B L (T*((N:ℝ)+1/2)) T i=signedMaterialHalfTurnColumn B L T (i+N):=by dsimp only [actualQuadraticHornReturnColumn,signedMaterialHalfTurnColumn];push_cast;ring
    simp only [split] at Lmt
    exact Lmt.imp ((tendsto_add_atTop_iff_nat N).mp) ((tendsto_add_atTop_iff_nat N).mp)
  by_cases up:0<k
  · have e:signedMaterialHorn B A k=genuinePositiveExteriorHorn B A:=by simp [signedMaterialHorn,up]
    rw [e] at an pos drop
    exact positive F k up an pos drop
  · have down:k<0:=lt_of_le_of_ne (le_of_not_gt up) kn
    let C:=starRingEnd ℂ
    let f(w:ℂ):ℂ:=C (F (C w))
    have m(w:ℂ)(hw:w∈genuinePositiveExteriorHorn B A):C w∈signedMaterialHorn B A k:=by simpa only [signedMaterialHorn,up,ite_false,Set.mem_preimage,C,Complex.conj_conj] using hw
    have a:AnalyticOnNhd ℂ f (genuinePositiveExteriorHorn B A):=fun w hw=>conjugation_of_the_argument_and_of_the_value_of_one_holomorphic_germ_is_analytic F (an _ (m w hw))
    have p(w:ℂ)(hw:w∈genuinePositiveExteriorHorn B A):0<(f w).re:=pos _ (m w hw)
    have d(w:ℂ)(hw:w∈genuinePositiveExteriorHorn B A):(f (w+((-k:ℝ):ℂ)*I)).re<(f w).re:=by
      have sh:C (w+((-k:ℝ):ℂ)*I)=C w+(k:ℂ)*I:=by simp [C]
      simpa only [f,sh,C,Complex.conj_re] using drop _ (m w hw)
    have targ(i:ℕ):C (signedMaterialHalfTurnColumn B L (-k) i)=signedMaterialHalfTurnColumn B L k i:=by simp [C,signedMaterialHalfTurnColumn];left;exact map_ofNat (starRingEnd ℂ) 2
    have alt:=positive f (-k) (neg_pos.mpr down) a p d
    have hval(i:ℕ):(f (signedMaterialHalfTurnColumn B L (-k) i)).im= -(F (signedMaterialHalfTurnColumn B L k i)).im:=by change (C (F (C _))).im=_;rw [targ];rfl
    simp only [hval] at alt
    obtain u|d:=alt
    · right
      exact (tendsto_neg_atTop_atBot.comp u).congr (fun _=>neg_neg _)
    · left
      exact (tendsto_neg_atBot_atTop.comp d).congr (fun _=>neg_neg _)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.strict_one_turn_order_of_a_positive_holomorphic_height_on_either_signed_true_horn_forces_its_conjugate_to_escape_on_the_original_halfphase_return_index_sequence
