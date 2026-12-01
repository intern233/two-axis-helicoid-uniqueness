import TwoAxisHelicoid.RhombicRegularPaths
import Mathlib.Tactic

namespace TwoAxisHelicoid
open Complex
set_option maxHeartbeats 1400000

theorem rhombic_real_lattice_iff {t : ℝ} (ht : 0<t) (x : ℝ) :
    (x:ℂ)∈(rhombicPeriodPair t ht).lattice ↔ ∃ m : ℤ,x=2*m := by
  rw [rhombic_mem_lattice_iff ht]
  constructor
  · rintro ⟨m,n,hr,hi⟩
    have hn : n=0 := by
      have h : (n:ℝ)=0 := (mul_eq_zero.mp (show (n:ℝ)*t=0 from hi.symm)).resolve_right ht.ne'
      exact_mod_cast h
    subst n
    exact ⟨m,by simpa using hr⟩
  · rintro ⟨m,hm⟩
    exact ⟨m,0,by simpa using hm,by simp⟩

theorem rhombic_lattice_height_unique {t s : ℝ} (ht : 0<t) (hs : 0<s)
    (same : ∀ z,z∈(rhombicPeriodPair t ht).lattice ↔ z∈(rhombicPeriodPair s hs).lattice) : t=s := by
  have bound {t s : ℝ} (ht : 0<t) (hs : 0<s)
      (mem : (rhombicPeriodPair t ht).ω₂∈(rhombicPeriodPair s hs).lattice) : s≤t := by
    obtain ⟨_,n,_,hi⟩ := (rhombic_mem_lattice_iff hs _).mp mem
    change (1+I*(t:ℂ)).im=(n:ℝ)*s at hi
    norm_num at hi
    have nr : (0:ℝ)<n := by nlinarith
    have ni : (0:ℤ)<n := by exact_mod_cast nr
    have one : (1:ℝ)≤n := by exact_mod_cast (show (1:ℤ)≤n by omega)
    nlinarith
  exact le_antisymm
    (bound hs ht ((same _).mpr (rhombicPeriodPair s hs).ω₂_mem_lattice))
    (bound ht hs ((same _).mp (rhombicPeriodPair t ht).ω₂_mem_lattice))

theorem rhombic_real_multiplier_rigidity {t s c : ℝ} (ht : 0<t) (hs : 0<s) (hc : c≠0)
    (period : ∀ z,z∈(rhombicPeriodPair t ht).lattice ↔ (c:ℂ)*z∈(rhombicPeriodPair s hs).lattice) :
    (c=1 ∨ c= -1) ∧ t=s := by
  have two : (2:ℂ)∈(rhombicPeriodPair t ht).lattice := (rhombicPeriodPair t ht).ω₁_mem_lattice
  have twos : (2:ℂ)∈(rhombicPeriodPair s hs).lattice := (rhombicPeriodPair s hs).ω₁_mem_lattice
  obtain ⟨m,hm⟩ := (rhombic_real_lattice_iff hs (2*c)).mp (by
    simpa only [ofReal_mul,ofReal_ofNat,mul_comm] using (period 2).mp two)
  have cm : c=(m:ℝ) := by linarith
  obtain ⟨n,hn⟩ := (rhombic_real_lattice_iff ht (2/c)).mp (by
    apply (period _).mpr
    have hcc : (c:ℂ)≠0 := ofReal_ne_zero.mpr hc
    have eq : (c:ℂ)*((2/c:ℝ):ℂ)=2 := by push_cast;field_simp
    rw [eq]
    exact twos)
  have cn : c*(n:ℝ)=1 := by
    have h:=congrArg (fun x : ℝ => x*c) hn
    rw [div_mul_cancel₀ _ hc] at h
    nlinarith
  have mn : m*n=1 := by exact_mod_cast (show (m:ℝ)*(n:ℝ)=1 by simpa only [cm] using cn)
  have signs : c=1 ∨ c= -1 := by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp mn with h | h
    · exact Or.inl (cm.trans (by simp [h.1]))
    · exact Or.inr (cm.trans (by simp [h.1]))
  refine ⟨signs,rhombic_lattice_height_unique ht hs ?_⟩
  intro z
  rcases signs with h | h
  · simpa only [h,ofReal_one,one_mul] using period z
  · simpa only [h,ofReal_neg,ofReal_one,neg_one_mul,neg_mem_iff] using period z

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.rhombic_real_lattice_iff
#print axioms TwoAxisHelicoid.rhombic_lattice_height_unique
#print axioms TwoAxisHelicoid.rhombic_real_multiplier_rigidity
