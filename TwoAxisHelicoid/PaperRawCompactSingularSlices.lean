import TwoAxisHelicoid.PaperRawSingularFiniteLength
import TwoAxisHelicoid.PaperFiniteCompactLipschitzFibers
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Metric Filter Topology Function MeasureTheory MeasureTheory.Measure
open scoped Topology NNReal ENNReal MeasureTheory

/-- Finite length, and almost-everywhere finite affine level slices,
on compact sets disjoint from the excluded point. -/
theorem local_graphs_give_finite_compact_slices {S:Set E3} (closedS:IsClosed S)
    (patch : ∀ o∈S,o≠0 →
      ∃ (ρ:ℝ) (f:E3→L[ℝ]ℝ) (γ:ℝ→E3) (K:ℝ≥0),0<ρ ∧ LipschitzWith K γ ∧ LeftInverse f γ ∧
      S∩ball o ρ=γ '' (f '' (S∩ball o ρ)) ∧ μH[1] (S∩ball o ρ)<⊤)
    {B:Set E3} (compact:IsCompact B) (nz:(0:E3)∉B) :
    μH[1] (B∩S)<⊤ ∧ ∀ h:E3→L[ℝ]ℝ,∀ᵐ t:ℝ,(B∩S∩h ⁻¹' {t}).Finite := by
  classical
  let J:=B∩S
  have jcomp:IsCompact J:=compact.inter_right closedS
  have nonzero (o:J) : o.val≠0 := fun eq=>nz (eq ▸ o.property.1)
  choose r f γ K rp lip left covers length using fun o:J=>patch o.val o.property.2 (nonzero o)
  let U (o:J):=ball o.val (r o)
  have cov : J⊆⋃ o:J,U o := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (rp _)⟩
  obtain ⟨I,sub⟩ := jcomp.elim_finite_subcover U (fun _=>isOpen_ball) cov
  constructor
  · apply lt_of_le_of_lt (measure_mono (t:=⋃ i∈(I:Set J),S∩U i) ?_)
      (measure_biUnion_lt_top I.finite_toSet (fun i _=>length i))
    intro x hx
    obtain ⟨i,hi,xi⟩ := mem_iUnion₂.mp (sub hx)
    exact mem_iUnion₂.mpr ⟨i,hi,hx.2,xi⟩
  intro h
  have piece (i:J) : ∀ᵐ t:ℝ,(B∩(S∩U i)∩h ⁻¹' {t}).Finite := by
    have L:=h.lipschitzWith.comp (lip i)
    filter_upwards [ae_finite_compact_real_lipschitz_fibers L] with t finite
    apply ((finite (f i '' B) (compact.image (f i).continuous)).image (γ i)).subset
    rintro x ⟨⟨xb,xp⟩,hx⟩
    have im : x∈γ i '' (f i '' (S∩U i)) := ((covers i) ▸ xp)
    obtain ⟨v,_,vEq⟩:=im
    have back : γ i (f i x)=x := by
      rw [←vEq,left i v]
    refine ⟨f i x,⟨⟨x,xb,rfl⟩,?_⟩,back⟩
    change h (γ i (f i x))=t
    rwa [back]
  filter_upwards [(eventually_all_finset I).mpr (fun i _=>piece i)] with t finite
  apply (I.finite_toSet.biUnion (fun i hi=>finite i hi)).subset
  rintro x ⟨xj,ht⟩
  obtain ⟨i,hi,xi⟩:=mem_iUnion₂.mp (sub xj)
  exact mem_iUnion₂.mpr ⟨i,hi,⟨xj.1,xj.2,xi⟩,ht⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.local_graphs_give_finite_compact_slices
