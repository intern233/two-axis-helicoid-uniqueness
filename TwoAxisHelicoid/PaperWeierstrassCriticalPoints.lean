import TwoAxisHelicoid.PaperWeierstrassZeroOrders

/-!
# All three ramification points, with their exact multiplicities

The lattice coordinate calculation identifies every nonzero 2-torsion
class, including both nonreal half-periods, rather than merely asserting
that doubling a critical point lies in the lattice.
-/

namespace TwoAxisHelicoid
open Complex Set

/-- The nonzero two-torsion classes are exactly the three listed
half-periods of the final paper. -/
theorem paper_rhombic_halfperiod_classes {t : ℝ} (ht : 0 < t) {a : ℂ}
    (ha : a ∉ (rhombicPeriodPair t ht).lattice) :
    2*a ∈ (rhombicPeriodPair t ht).lattice ↔
      a-1 ∈ (rhombicPeriodPair t ht).lattice ∨
      a-(1+I*t)/2 ∈ (rhombicPeriodPair t ht).lattice ∨
      a-(1+(1+I*t)/2) ∈ (rhombicPeriodPair t ht).lattice := by
  let L := rhombicPeriodPair t ht
  constructor
  · intro h
    obtain ⟨m,n,he⟩ := PeriodPair.mem_lattice.mp h
    change (m:ℂ)*2+(n:ℂ)*(1+I*t)=2*a at he
    have hm : (m:ℂ)=2*((m/2:ℤ):ℂ)+((m%2:ℤ):ℂ) := by
      exact_mod_cast (show m=2*(m/2)+m%2 by omega)
    have hn : (n:ℂ)=2*((n/2:ℤ):ℂ)+((n%2:ℤ):ℂ) := by
      exact_mod_cast (show n=2*(n/2)+n%2 by omega)
    have hv : ((m/2:ℤ):ℂ)*2+((n/2:ℤ):ℂ)*(1+I*t) ∈ L.lattice :=
      PeriodPair.mem_lattice.mpr ⟨m/2,n/2,rfl⟩
    have heq : a-(((m%2:ℤ):ℂ)+((n%2:ℤ):ℂ)*(1+I*t)/2) =
        ((m/2:ℤ):ℂ)*2+((n/2:ℤ):ℂ)*(1+I*t) := by
      linear_combination (-1/2:ℂ)*he+hm+(1+I*t)/2*hn
    have hsmall : a-(((m%2:ℤ):ℂ)+((n%2:ℤ):ℂ)*(1+I*t)/2) ∈ L.lattice := heq.symm ▸ hv
    rcases Int.emod_two_eq_zero_or_one m with hm0|hm1 <;>
      rcases Int.emod_two_eq_zero_or_one n with hn0|hn1
    · simp only [hm0,hn0,Int.cast_zero,zero_mul,zero_div,add_zero,sub_zero] at hsmall
      exact (ha hsmall).elim
    · exact Or.inr (Or.inl (by simpa only [hm0,hn1,Int.cast_zero,Int.cast_one,
        one_mul,zero_add] using hsmall))
    · exact Or.inl (by simpa only [hm1,hn0,Int.cast_zero,Int.cast_one,
        zero_mul,zero_div,add_zero] using hsmall)
    · exact Or.inr (Or.inr (by simpa only [hm1,hn1,Int.cast_one,one_mul] using hsmall))
  · intro h
    rcases h with h|h|h
    · have hh := L.lattice.add_mem (L.lattice.add_mem h h) L.ω₁_mem_lattice
      convert hh using 1
      change 2*a=(a-1+(a-1))+2
      ring
    · have hh := L.lattice.add_mem (L.lattice.add_mem h h) L.ω₂_mem_lattice
      convert hh using 1
      change 2*a=(a-(1+I*t)/2+(a-(1+I*t)/2))+(1+I*t)
      ring
    · have hh := L.lattice.add_mem (L.lattice.add_mem h h) (L.lattice.add_mem L.ω₁_mem_lattice L.ω₂_mem_lattice)
      convert hh using 1
      change 2*a=(a-(1+(1+I*t)/2)+(a-(1+(1+I*t)/2)))+(2+(1+I*t))
      ring

/-- Exact zero locations and simple multiplicities in Lemma 2.8(1). -/
theorem paper_lemma_2_8_critical_points {t : ℝ} (ht : 0 < t) {a : ℂ}
    (ha : a ∉ (rhombicPeriodPair t ht).lattice) :
    ((rhombicPeriodPair t ht).derivWeierstrassP a = 0 ↔
      a-1 ∈ (rhombicPeriodPair t ht).lattice ∨
      a-(1+I*t)/2 ∈ (rhombicPeriodPair t ht).lattice ∨
      a-(1+(1+I*t)/2) ∈ (rhombicPeriodPair t ht).lattice) ∧
    ((rhombicPeriodPair t ht).derivWeierstrassP a = 0 →
      analyticOrderAt (rhombicPeriodPair t ht).derivWeierstrassP a = 1) :=
  ⟨(rhombic_weierstrassP_critical_iff_of_pos ht ht ha).trans
      (paper_rhombic_halfperiod_classes ht ha),paper_wp_critical_zero_simple ht ha⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.paper_lemma_2_8_critical_points
