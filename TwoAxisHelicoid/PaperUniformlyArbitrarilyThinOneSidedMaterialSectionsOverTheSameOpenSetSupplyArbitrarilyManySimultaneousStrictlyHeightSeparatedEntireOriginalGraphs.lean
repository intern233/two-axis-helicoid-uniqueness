import TwoAxisHelicoid.PaperEveryNearFaceStrictSlabLimitDiskWithUniformSpatialChordsGeneratesTrueProjectedOriginalMaterialSectionsEntirelyInAnArbitrarilyThinStrictInteriorBand
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology ContDiff

/-- Successive narrower height bands produce finitely many sheets at
the same indices, over exactly the same domain. The height separation
holds even when the two points are at different base coordinates. -/
theorem arbitrarily_thin_sections_with_a_positive_interior_margin_give_arbitrarily_many_uniformly_separated_simultaneous_sections
    {ι X G:Type*}(l:Filter ι)(B:Set X)(ok:ι→G→Prop)(h:ι→G→X→ℝ)
    (one:∀ε>0,∃a>0,∀ᶠ i in l,∃g:G,ok i g ∧ ∀z∈B,a≤h i g z ∧ h i g z<ε)
    (N:ℕ)(ε:ℝ)(ep:0<ε):
    ∃a>0,∀ᶠ i in l,∃g:ℕ→G,(∀j<N,ok i (g j) ∧ ∀z∈B,a≤h i (g j) z ∧ h i (g j) z<ε) ∧
      ∀j<N,∀k<N,j<k→∀z∈B,∀w∈B,h i (g k) w+a≤h i (g j) z := by
  induction N with
  | zero =>
    obtain ⟨a,ap,old⟩:=one ε ep
    refine ⟨a,ap,?_⟩
    filter_upwards [old] with i ⟨u,_⟩
    exact ⟨fun _=>u,by simp,by simp⟩
  | succ N ih =>
    obtain ⟨a,ap,old⟩:=ih
    obtain ⟨b,bp,newg⟩:=one (min ε (a/3)) (lt_min ep (by positivity))
    let c:=min b (a/3)
    have cp:0<c:=lt_min bp (by positivity)
    have cb:c≤b:=min_le_left _ _
    have ca:c≤a/3:=min_le_right _ _
    refine ⟨c,cp,?_⟩
    filter_upwards [old,newg] with i ⟨u,base,separate⟩ ⟨v,good,thin⟩
    let g:=fun j=>if j=N then v else u j
    refine ⟨g,?_,?_⟩
    · intro j jn
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ jn) with jl|rfl
      · rw [show g j=u j by simp [g,jl.ne]]
        exact ⟨(base j jl).1,fun z hz=>⟨le_trans (by linarith only [ca,ap]) ((base j jl).2 z hz).1,((base j jl).2 z hz).2⟩⟩
      · rw [show g j=v by simp [g]]
        exact ⟨good,fun z hz=>⟨cb.trans (thin z hz).1,((thin z hz).2).trans_le (min_le_left _ _)⟩⟩
    · intro j _ k kn jk z hz w hw
      have jl:j<N:=lt_of_lt_of_le jk (Nat.le_of_lt_succ kn)
      rw [show g j=u j by simp [g,jl.ne]]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ kn) with kl|rfl
      · rw [show g k=u k by simp [g,kl.ne]]
        linarith only [separate j jl k kl jk z hz w hw,ca,ap]
      · rw [show g k=v by simp [g]]
        have wsmall:=((thin w hw).2).trans_le (min_le_right _ _)
        linarith only [wsmall,((base j jl).2 z hz).1,ca,ap]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.arbitrarily_thin_sections_with_a_positive_interior_margin_give_arbitrarily_many_uniformly_separated_simultaneous_sections
