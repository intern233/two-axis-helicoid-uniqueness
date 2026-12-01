import TwoAxisHelicoid.RhombicFixedLoci
import TwoAxisHelicoid.PeriodTorusTopology
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Homeomorph.Lemmas

/-! The fixed loci in Lemma 2.7(1) are actual embedded circles,
with the literal closed fundamental-interval images in the manuscript. -/

namespace TwoAxisHelicoid
open Complex Set Topology

noncomputable def paperRealLineTorusHom (L : PeriodPair) (v : ℂ) : ℝ →+ PeriodTorus L where
  toFun x := periodTorusProjection L (v*(x:ℂ))
  map_zero' := by simp [periodTorusProjection]
  map_add' x y := by simp [periodTorusProjection,mul_add]

noncomputable def paperTorusCircle (L : PeriodPair) (v : ℂ) (p : ℝ)
    (hk : (paperRealLineTorusHom L v).ker=AddSubgroup.zmultiples p) :
    AddCircle p →+ PeriodTorus L :=
  QuotientAddGroup.lift _ (paperRealLineTorusHom L v) (by rw [hk])

@[simp] theorem paperTorusCircle_coe (L : PeriodPair) (v : ℂ) (p : ℝ)
    (hk : (paperRealLineTorusHom L v).ker=AddSubgroup.zmultiples p) (x : ℝ) :
    paperTorusCircle L v p hk (x:AddCircle p)=periodTorusProjection L (v*(x:ℂ)) := rfl

theorem paperTorusCircle_continuous (L : PeriodPair) (v : ℂ) (p : ℝ)
    (hk : (paperRealLineTorusHom L v).ker=AddSubgroup.zmultiples p) :
    Continuous (paperTorusCircle L v p hk) := by
  apply QuotientAddGroup.isOpenQuotientMap_mk.continuous_comp_iff.mp
  exact QuotientAddGroup.continuous_mk.comp (continuous_const.mul Complex.continuous_ofReal)

theorem paperTorusCircle_injective (L : PeriodPair) (v : ℂ) (p : ℝ)
    (hk : (paperRealLineTorusHom L v).ker=AddSubgroup.zmultiples p) :
    Function.Injective (paperTorusCircle L v p hk) :=
  (QuotientAddGroup.injective_lift_iff _ _ _).mpr hk.symm

theorem paperTorusCircle_isClosedEmbedding (L : PeriodPair) (v : ℂ) {p : ℝ} (hp : 0<p)
    (hk : (paperRealLineTorusHom L v).ker=AddSubgroup.zmultiples p) :
    IsClosedEmbedding (paperTorusCircle L v p hk) := by
  let : Fact (0<p) := ⟨hp⟩
  let : T1Space (PeriodTorus L) := QuotientAddGroup.t1Space_iff.mpr L.isClosed_lattice
  exact (paperTorusCircle_continuous L v p hk).isClosedEmbedding
    (paperTorusCircle_injective L v p hk)

theorem paperTorusCircle_range (L : PeriodPair) (v : ℂ) (p : ℝ)
    (hk : (paperRealLineTorusHom L v).ker=AddSubgroup.zmultiples p) :
    range (paperTorusCircle L v p hk)=
      range (fun x : ℝ => periodTorusProjection L (v*(x:ℂ))) := by
  ext q
  constructor
  · rintro ⟨a,rfl⟩
    obtain ⟨x,rfl⟩ := Quotient.exists_rep a
    exact ⟨x,rfl⟩
  · rintro ⟨x,rfl⟩
    exact ⟨(x:AddCircle p),rfl⟩

theorem paperTorusCircle_range_interval (L : PeriodPair) (v : ℂ) {p : ℝ} (hp : 0<p)
    (hk : (paperRealLineTorusHom L v).ker=AddSubgroup.zmultiples p) :
    range (paperTorusCircle L v p hk)=
      (fun x : ℝ => periodTorusProjection L (v*(x:ℂ))) '' Icc 0 p := by
  let : Fact (0<p) := ⟨hp⟩
  have he := AddCircle.coe_image_Icc_eq p 0
  simp only [zero_add] at he
  ext q
  constructor
  · rintro ⟨a,rfl⟩
    have ha : a∈(fun x : ℝ => (x:AddCircle p)) '' Icc 0 p := by rw [he]; trivial
    obtain ⟨x,hx,rfl⟩ := ha
    exact ⟨x,hx,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨(x:AddCircle p),rfl⟩

theorem paper_real_axis_kernel {t : ℝ} (ht : 0<t) :
    (paperRealLineTorusHom (rhombicPeriodPair t ht) 1).ker=AddSubgroup.zmultiples (2:ℝ) := by
  ext x
  change periodTorusProjection _ (1*(x:ℂ))=0 ↔ _
  rw [one_mul,periodTorusProjection_eq_zero,rhombic_mem_lattice_iff ht,
    AddSubgroup.mem_zmultiples_iff]
  simp only [Complex.ofReal_re,Complex.ofReal_im,zsmul_eq_mul]
  constructor
  · rintro ⟨m,n,hr,hi⟩
    have hn : (n:ℝ)=0 := (mul_eq_zero.mp hi.symm).resolve_right ht.ne'
    exact ⟨m,by linarith⟩
  · rintro ⟨m,hm⟩
    exact ⟨m,0,by simpa [mul_comm] using hm.symm,by simp⟩

theorem paper_imaginary_axis_kernel {t : ℝ} (ht : 0<t) :
    (paperRealLineTorusHom (rhombicPeriodPair t ht) I).ker=AddSubgroup.zmultiples (2*t) := by
  ext x
  change periodTorusProjection _ (I*(x:ℂ))=0 ↔ _
  rw [periodTorusProjection_eq_zero,rhombic_mem_lattice_iff ht,
    AddSubgroup.mem_zmultiples_iff]
  simp only [Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,sub_zero,one_mul,zero_add,
    zsmul_eq_mul]
  constructor
  · rintro ⟨m,n,hr,hi⟩
    refine ⟨-m,?_⟩
    push_cast
    nlinarith
  · rintro ⟨m,hm⟩
    refine ⟨-m,2*m,?_,?_⟩ <;> push_cast <;> nlinarith

noncomputable def paperHorizontalCircle {t : ℝ} (ht : 0<t) :=
  paperTorusCircle (rhombicPeriodPair t ht) 1 2 (paper_real_axis_kernel ht)

noncomputable def paperVerticalCircle {t : ℝ} (ht : 0<t) :=
  paperTorusCircle (rhombicPeriodPair t ht) I (2*t) (paper_imaginary_axis_kernel ht)

theorem paper_horizontal_circle_range {t : ℝ} (ht : 0<t) :
    range (paperHorizontalCircle ht)=
      {q : PeriodTorus (rhombicPeriodPair t ht) | rhombicHorizontalReflection ht q=q} := by
  rw [paperHorizontalCircle,paperTorusCircle_range]
  ext q
  simpa only [one_mul,mem_range,mem_ofPred_eq] using (rhombic_horizontal_fixed_iff_real ht q).symm

theorem paper_vertical_circle_range {t : ℝ} (ht : 0<t) :
    range (paperVerticalCircle ht)=
      {q : PeriodTorus (rhombicPeriodPair t ht) | rhombicVerticalReflection ht q=q} := by
  rw [paperVerticalCircle,paperTorusCircle_range]
  ext q
  exact (rhombic_vertical_fixed_iff_imaginary ht q).symm

theorem paper_fixed_loci_intervals {t : ℝ} (ht : 0<t) :
    {q : PeriodTorus (rhombicPeriodPair t ht) | rhombicHorizontalReflection ht q=q}=
      (fun x : ℝ => periodTorusProjection (rhombicPeriodPair t ht) (x:ℂ)) '' Icc 0 2 ∧
    {q : PeriodTorus (rhombicPeriodPair t ht) | rhombicVerticalReflection ht q=q}=
      (fun x : ℝ => periodTorusProjection (rhombicPeriodPair t ht) (I*(x:ℂ))) '' Icc 0 (2*t) := by
  constructor
  · rw [← paper_horizontal_circle_range ht]
    simpa only [paperHorizontalCircle,one_mul] using
      paperTorusCircle_range_interval (rhombicPeriodPair t ht) 1 (by norm_num : (0:ℝ)<2)
        (paper_real_axis_kernel ht)
  · rw [← paper_vertical_circle_range ht]
    exact paperTorusCircle_range_interval (rhombicPeriodPair t ht) I (by positivity)
      (paper_imaginary_axis_kernel ht)

noncomputable def paperHorizontalFixedCircleHomeomorph {t : ℝ} (ht : 0<t) :
    AddCircle (2:ℝ) ≃ₜ
      {q : PeriodTorus (rhombicPeriodPair t ht) // rhombicHorizontalReflection ht q=q} :=
  (paperTorusCircle_isClosedEmbedding (rhombicPeriodPair t ht) 1 (by norm_num)
    (paper_real_axis_kernel ht)).isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr (paper_horizontal_circle_range ht))

noncomputable def paperVerticalFixedCircleHomeomorph {t : ℝ} (ht : 0<t) :
    AddCircle (2*t) ≃ₜ
      {q : PeriodTorus (rhombicPeriodPair t ht) // rhombicVerticalReflection ht q=q} :=
  (paperTorusCircle_isClosedEmbedding (rhombicPeriodPair t ht) I (by positivity)
    (paper_imaginary_axis_kernel ht)).isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr (paper_vertical_circle_range ht))

theorem paper_lattice_imaginary_parts {t : ℝ} (ht : 0<t) :
    Complex.im '' ((rhombicPeriodPair t ht).lattice : Set ℂ)=
      (AddSubgroup.zmultiples t : Set ℝ) := by
  ext y
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨m,n,_,hi⟩ := (rhombic_mem_lattice_iff ht z).mp hz
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨n,by simpa only [zsmul_eq_mul] using hi.symm⟩
  · intro hy
    obtain ⟨n,hn⟩ := AddSubgroup.mem_zmultiples_iff.mp hy
    refine ⟨(n:ℂ)+I*((n:ℝ)*t:ℝ),?_,?_⟩
    · apply (rhombic_mem_lattice_iff ht _).mpr
      exact ⟨0,n,by simp,by simp⟩
    · simpa only [Complex.add_im,Complex.intCast_im,Complex.mul_im,
        Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,
        zero_mul,mul_zero,zero_add,one_mul,zsmul_eq_mul] using hn

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.paperHorizontalFixedCircleHomeomorph
#print axioms TwoAxisHelicoid.paperVerticalFixedCircleHomeomorph
#print axioms TwoAxisHelicoid.paper_fixed_loci_intervals
#print axioms TwoAxisHelicoid.paper_lattice_imaginary_parts
