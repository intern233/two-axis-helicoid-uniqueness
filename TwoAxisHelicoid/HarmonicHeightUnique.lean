import TwoAxisHelicoid.HarmonicNullLift
import TwoAxisHelicoid.EvenMeromorphicDoublePole
import TwoAxisHelicoid.NullHeightReduction

/-! Unique height normalization from the actual immersion and its measured
height pole, with no choice of Gauss orientation. -/
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter
open scoped Topology ComplexConjugate
set_option maxHeartbeats 2000000

def NormalizedHeightCoefficient {t : ℝ} (ht : 0<t) (f : ℂ → ℂ) (c : ℝ) : Prop :=
  c≠0 ∧ ∀ z∉(rhombicPeriodPair t ht).lattice,
    f z=I*(c:ℂ)*((rhombicPeriodPair t ht).weierstrassP z-((Real.pi/t-(thetaEtaExpression t).re:ℝ):ℂ))

theorem normalizedHeightCoefficient_unique {t : ℝ} (ht : 0<t) {f : ℂ → ℂ} {c d : ℝ}
    (hc : NormalizedHeightCoefficient ht f c) (hd : NormalizedHeightCoefficient ht f d) : c=d := by
  have one : ((1/4:ℝ):ℂ)∉(rhombicPeriodPair t ht).lattice :=
    real_not_mem_rhombic_lattice_of_pos ht (by norm_num) (by norm_num)
  have two : ((1/2:ℝ):ℂ)∉(rhombicPeriodPair t ht).lattice :=
    real_not_mem_rhombic_lattice_of_pos ht (by norm_num) (by norm_num)
  have e₁:=(hc.2 _ one).symm.trans (hd.2 _ one)
  have e₂:=(hc.2 _ two).symm.trans (hd.2 _ two)
  have wp:=rhombic_weierstrassP_strictAnti_of_pos ht ht
    (show (1/4:ℝ)∈Ioo 0 1 by norm_num) (show (1/2:ℝ)∈Ioo 0 1 by norm_num)
    (by norm_num : (1/4:ℝ)<1/2)
  have ne : (rhombicPeriodPair t ht).weierstrassP ((1/4:ℝ):ℂ)-
      (rhombicPeriodPair t ht).weierstrassP ((1/2:ℝ):ℂ)≠0 := by
    intro h
    exact (ne_of_gt wp) (congrArg Complex.re (sub_eq_zero.mp h))
  have eq : I*((c:ℂ)-d)*((rhombicPeriodPair t ht).weierstrassP ((1/4:ℝ):ℂ)-
      (rhombicPeriodPair t ht).weierstrassP ((1/2:ℝ):ℂ))=0 := by
    linear_combination e₁-e₂
  exact Complex.ofReal_injective (sub_eq_zero.mp ((mul_eq_zero.mp
    ((mul_eq_zero.mp eq).resolve_right ne)).resolve_left I_ne_zero))

theorem harmonic_height_unique {t : ℝ} (ht : 0<t) {X : ℂ → Fin 3 → ℝ}
    (hX : TwoAxisHarmonicConformalImmersion (rhombicPeriodPair t ht) X)
    (order : meromorphicOrderAt (fun z=>immersionComplexCoefficient X z 2) 0=(-2:ℤ)) :
    ∃! c : ℝ,NormalizedHeightCoefficient ht (fun z=>immersionComplexCoefficient X z 2) c := by
  let L:=rhombicPeriodPair t ht
  let p:=puncturedImmersionCoefficient L X
  have hp:=hX.null_differential (fun _ hz=>rhombic_conj_mem ht hz)
  have off : ∀ᶠ z in 𝓝[≠] (0:ℂ),z∉L.lattice := by
    filter_upwards [nhdsWithin_le_nhds (L.compl_lattice_sdiff_singleton_mem_nhds 0),self_mem_nhdsWithin] with z hz hn h
    exact hz ⟨h,hn⟩
  have same : (fun z=>p z 2) =ᶠ[𝓝[≠] (0:ℂ)] fun z=>immersionComplexCoefficient X z 2 :=
    off.mono fun z hz=>congrFun (puncturedImmersionCoefficient_eq hz) 2
  have ord : meromorphicOrderAt (fun z=>p z 2) 0=(-2:ℤ) := (meromorphicOrderAt_congr same).trans order
  have mer : MeromorphicAt (fun z=>p z 2) 0 :=
    meromorphicAt_of_meromorphicOrderAt_ne_zero (by rw [ord];norm_num)
  have even : ∀ᶠ z in 𝓝[≠] (0:ℂ),p (-z) 2=p z 2 :=
    off.mono fun z hz=>congrFun (hp.neg z hz) 2
  obtain ⟨A,r,hA,ar,polar⟩ := even_meromorphic_double_pole_principal_part mer ord even
  have polar' : ∀ᶠ z in 𝓝 (0:ℂ),z≠0 → p z 2=A/z^2+r z := by
    simpa only [eventually_nhdsWithin_iff,mem_compl_iff,mem_singleton_iff] using polar
  have analytic (z : ℂ) (hz : z∉L.lattice) := puncturedImmersionCoefficient_analyticAt hX hz 2
  have df (z : ℂ) (hz : z∉L.lattice) :
      HasFDerivAt (fun w=>X w 2) (realCoefficientDerivative (p z 2)) z := by
    rw [show p z=immersionComplexCoefficient X z from puncturedImmersionCoefficient_eq hz]
    exact scalarComplexCoefficient_hasFDerivAt ((hX.harmonic z hz 2).1.differentiableAt two_ne_zero)
  have period:=actual_height_primitive_sloping_period_zero ht (fun z hz=>(analytic z hz).differentiableAt)
    df (fun z hz ω hω=>congrFun (hX.periodic z hz ω hω) 2)
  obtain ⟨c,hc,form⟩ := rhombic_height_coefficient_classification ht hA
    (fun z hz=>(analytic z hz).differentiableAt)
    (fun z ω hω=>congrFun (hp.periodic z ω hω) 2) ar polar'
    (fun z hz=>congrFun (hp.conjugation z hz) 2) period
  have result : NormalizedHeightCoefficient ht (fun z=>immersionComplexCoefficient X z 2) c := by
    refine ⟨hc,?_⟩
    intro z hz
    exact (congrFun (puncturedImmersionCoefficient_eq (X:=X) hz) 2).symm.trans (form z hz)
  exact ⟨c,result,fun d hd=>normalizedHeightCoefficient_unique ht hd result⟩

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.normalizedHeightCoefficient_unique
#print axioms TwoAxisHelicoid.harmonic_height_unique
