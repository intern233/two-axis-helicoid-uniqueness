import TwoAxisHelicoid.RhombicReflectionIntersection

/-! The fixed-locus and origin clauses of Definition-Proposition6.1(3),
for any normalized marking of the actual two-reflection space. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Topology
open scoped Topology ComplexConjugate
set_option maxHeartbeats 1400000

theorem marked_fixed_locus_image {Y T : Type*} [TopologicalSpace Y] [TopologicalSpace T]
    [Zero T] (J : Y ≃ₜ T) (E : Y) (R : Y → Y) (r : T → T)
    (zero : J E=0) (comm : ∀ x,J (R x)=r (J x)) :
    J '' {x | R x=x ∧ x≠E}={q | r q=q ∧ q≠0} := by
  ext q
  constructor
  · rintro ⟨x,⟨hx,hn⟩,rfl⟩
    refine ⟨(comm x).symm.trans (congrArg J hx),?_⟩
    intro h
    exact hn (J.injective (h.trans zero.symm))
  · rintro ⟨hq,hn⟩
    refine ⟨J.symm q,⟨?_,?_⟩,J.apply_symm_apply q⟩
    · apply J.injective
      rw [comm,J.apply_symm_apply,hq]
    · intro h
      exact hn ((J.apply_symm_apply q).symm.trans ((congrArg J h).trans zero))

theorem paper_rhombic_marking_incidence {Y : Type*} [TopologicalSpace Y]
    (E O : Y) (A B : Set Y) (R Q : Y → Y) {t : ℝ} (ht : 0<t)
    (J : Y ≃ₜ PeriodTorus (rhombicPeriodPair t ht))
    (zero : J E=0) (noA : E∉A) (noB : E∉B) (inO : O∈A∩B)
    (fixedR : ∀ x,R x=x ↔ x=E ∨ x∈A)
    (fixedQ : ∀ x,Q x=x ↔ x=E ∨ x∈B)
    (refl : ∀ x,J (R x)=rhombicHorizontalReflection ht (J x))
    (reflQ : ∀ x,J (Q x)=rhombicVerticalReflection ht (J x)) :
    (∀ x,J (Q (R x))= -J x) ∧
      J O=periodTorusProjection (rhombicPeriodPair t ht) 1 ∧
      J '' A=(range fun r : ℝ => periodTorusProjection (rhombicPeriodPair t ht) (r:ℂ))\{0} ∧
      J '' B=(range fun r : ℝ => periodTorusProjection (rhombicPeriodPair t ht) (I*r))\{0} := by
  have loci (C : Set Y) (r : Y → Y) (no : E∉C)
      (fixed : ∀ x,r x=x ↔ x=E ∨ x∈C) : {x | r x=x ∧ x≠E}=C := by
    ext x
    constructor
    · rintro ⟨h,hn⟩
      exact (fixed x).mp h |>.resolve_left hn
    · intro h
      exact ⟨(fixed x).mpr (Or.inr h),fun he => no (he ▸ h)⟩
  have realImage:=marked_fixed_locus_image J E R (rhombicHorizontalReflection ht) zero refl
  have imagImage:=marked_fixed_locus_image J E Q (rhombicVerticalReflection ht) zero reflQ
  rw [loci A R noA fixedR] at realImage
  rw [loci B Q noB fixedQ] at imagImage
  have both : rhombicHorizontalReflection ht (J O)=J O ∧ rhombicVerticalReflection ht (J O)=J O := by
    constructor
    · exact (refl O).symm.trans (congrArg J ((fixedR O).mpr (Or.inr inO.1)))
    · exact (reflQ O).symm.trans (congrArg J ((fixedQ O).mpr (Or.inr inO.2)))
  have origin : J O=periodTorusProjection (rhombicPeriodPair t ht) 1 := by
    apply ((rhombic_reflections_common_fixed_points ht (J O)).mp both).resolve_left
    intro h
    have oe : O=E := J.injective (h.trans zero.symm)
    exact noA (oe ▸ inO.1)
  refine ⟨?_,origin,?_,?_⟩
  · intro x
    rw [reflQ,refl]
    obtain ⟨z,hz⟩ := Quotient.exists_rep (J x)
    rw [← hz]
    change rhombicVerticalReflection ht (rhombicHorizontalReflection ht
      (periodTorusProjection (rhombicPeriodPair t ht) z))= -periodTorusProjection (rhombicPeriodPair t ht) z
    rw [rhombicHorizontalReflection_projection,rhombicVerticalReflection_projection,starRingEnd_self_apply]
    rfl
  · rw [realImage]
    ext q
    exact and_congr (rhombic_horizontal_fixed_iff_real ht q) Iff.rfl
  · rw [imagImage]
    ext q
    exact and_congr (rhombic_vertical_fixed_iff_imaginary ht q) Iff.rfl

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_rhombic_marking_incidence
