import TwoAxisHelicoid.PaperSpinCompactBranchCurve

set_option linter.style.haveILetI false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Function
open scoped Topology OnePoint ContDiff Manifold

theorem spinAffine_projection_surjective (S : Finset ℂ) : Surjective (fun q : SpinAffineSheet S=>q.val.1) :=
  fun x=>⟨⟨(x,Complex.sqrt (spinBranchPolynomial S x)),complex_sqrt_square _⟩,rfl⟩

/-- Even at a simple branch, every open subset of the surface has open
projection to the base. This is proved by a continuous local section at
the branch value, where both choices of the square root tend to zero. -/
theorem spinAffine_projection_open (S : Finset ℂ) : IsOpenMap (fun q : SpinAffineSheet S=>q.val.1) := by
  intro U openU
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨q,hq,rfl⟩
  let x := q.val.1
  let y := q.val.2
  have sect : ∃ h : ℂ→SpinAffineSheet S,ContinuousAt h x ∧ h x=q ∧ ∀ z,(h z).val.1=z := by
    by_cases reg : x∉S
    · let h := fun z=>(⟨(z,spinBranchLocalSquareRoot S x y z),spinBranchLocalSquareRoot_square reg q.property z⟩ : SpinAffineSheet S)
      exact ⟨h,tendsto_subtype_rng.mpr (continuousAt_id.prodMk (spinBranchLocalSquareRoot_analytic reg).continuousAt),
        Subtype.ext (Prod.ext rfl (spinBranchLocalSquareRoot_point reg)),fun _=>rfl⟩
    · have atzero : spinBranchPolynomial S x=0 := not_ne_iff.mp fun nz=>reg ((spinBranchPolynomial_ne_zero S x).mp nz)
      have ny : y=0 := by
        have curve : y^2=0 := q.property.trans atzero
        exact sq_eq_zero_iff.mp curve
      let h := fun z=>(⟨(z,Complex.sqrt (spinBranchPolynomial S z)),complex_sqrt_square _⟩ : SpinAffineSheet S)
      have cont : ContinuousAt Complex.sqrt (spinBranchPolynomial S x) := atzero ▸ Complex.continuousAt_sqrt (Or.inl (by simp))
      exact ⟨h,tendsto_subtype_rng.mpr (continuousAt_id.prodMk (cont.comp (spinBranchPolynomial_analytic S x).continuousAt)),
        Subtype.ext (Prod.ext rfl (by change Complex.sqrt (spinBranchPolynomial S x)=y; rw [atzero,Complex.sqrt_zero,ny])),fun _=>rfl⟩
  obtain ⟨h,hc,eq,right⟩ := sect
  filter_upwards [hc.eventually (openU.mem_nhds (eq.symm ▸ hq))] with z hz
  exact ⟨h z,hz,right z⟩

/-- The compact double cover is connected because the projection is open
and closed and a branch value has exactly one preimage. -/
theorem spinAffine_preconnected (S : Finset ℂ) (nonempty : S.Nonempty) : PreconnectedSpace (SpinAffineSheet S) := by
  apply preconnectedSpace_iff_clopen.mpr
  intro U clopen
  let px := fun q : SpinAffineSheet S=>q.val.1
  have whole (A : Set (SpinAffineSheet S)) (cl : IsClopen A) (n : A.Nonempty) : px '' A=univ := by
    have closed : IsClopen (px '' A) := ⟨(spinAffine_projection_proper S).isClosedMap A cl.1,spinAffine_projection_open S A cl.2⟩
    exact (isClopen_iff.mp closed).resolve_left (n.image px).ne_empty
  by_cases empty : U=∅
  · exact Or.inl empty
  · right
    by_contra miss
    have first := whole U clopen (nonempty_iff_ne_empty.mpr empty)
    have second := whole Uᶜ clopen.compl (nonempty_compl.mpr miss)
    obtain ⟨e,he⟩ := nonempty
    have van : spinBranchPolynomial S e=0 := not_ne_iff.mp fun h=>(spinBranchPolynomial_ne_zero S e).mp h he
    have unique (a b : SpinAffineSheet S) (ha : px a=e) (hb : px b=e) : a=b := by
      have az : a.val.2^2=0 := a.property.trans ((congrArg (spinBranchPolynomial S) ha).trans van)
      have bz : b.val.2^2=0 := b.property.trans ((congrArg (spinBranchPolynomial S) hb).trans van)
      exact Subtype.ext (Prod.ext (ha.trans hb.symm) ((sq_eq_zero_iff.mp az).trans (sq_eq_zero_iff.mp bz).symm))
    obtain ⟨a,au,ae⟩ := ((Set.ext_iff.mp first) e).mpr (mem_univ e)
    obtain ⟨b,bu,be⟩ := ((Set.ext_iff.mp second) e).mpr (mem_univ e)
    exact bu (unique a b ae be ▸ au)

theorem spinAffine_noncompact (S : Finset ℂ) : NoncompactSpace (SpinAffineSheet S) := by
  apply not_compactSpace_iff.mp
  intro compact
  have impossible := isCompact_univ.image (spinAffine_projection_proper S).continuous
  rw [image_univ,(spinAffine_projection_surjective S).range_eq] at impossible
  exact (not_compactSpace_iff.mpr (inferInstance : NoncompactSpace ℂ)) ⟨impossible⟩

theorem spinCompactBranchCurve_topology (S : Finset ℂ) (nonempty : S.Nonempty) :
    CompactSpace (OnePoint (SpinAffineSheet S)) ∧ T2Space (OnePoint (SpinAffineSheet S)) ∧
      ConnectedSpace (OnePoint (SpinAffineSheet S)) := by
  have := (spinAffineSheet_closed S).locallyCompactSpace
  have := spinAffine_preconnected S nonempty
  have := spinAffine_noncompact S
  exact ⟨inferInstance,inferInstance,inferInstance⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinAffine_projection_open
#print axioms TwoAxisHelicoid.Paper.spinCompactBranchCurve_topology

