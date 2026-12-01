import TwoAxisHelicoid.GaussDivisorMarkingChoice
import TwoAxisHelicoid.GaussDivisorCongruence
import TwoAxisHelicoid.PaperHeightNegativeMarking

/-! The unique choice between J and -J places the actual original
stereographic Gauss zero at +a. No ambient reflection is performed. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter
open scoped Topology
set_option maxHeartbeats 2000000

def paperMarkedGauss {M : Set E3} {L : PeriodPair} (N : E3 → E3)
    (J : OnePoint M ≃ₜ PeriodTorus L) (z : ℂ) : ℂ :=
  stereoGauss (N (coordinateToEuclidean (paperMarkedCover J z)))

theorem paper_marked_gauss_negative {M : Set E3} {L : PeriodPair} (N : E3 → E3)
    (J : OnePoint M ≃ₜ PeriodTorus L) :
    paperMarkedGauss N (J.trans (Homeomorph.neg _))=fun z=>paperMarkedGauss N J (-z) := by
  funext z
  unfold paperMarkedGauss
  rw [paper_marked_cover_negative]

theorem paper_marked_gauss_unique_choice {M : Set E3} {t a : ℝ} (ht : 0<t) (ha : a∈Ioo (0:ℝ) 1)
    (N : E3 → E3) (J : OnePoint M ≃ₜ PeriodTorus (rhombicPeriodPair t ht))
    (hX : TwoAxisHarmonicConformalImmersion (rhombicPeriodPair t ht) (paperMarkedCover J))
    (actual : ∀ z∉(rhombicPeriodPair t ht).lattice,
      paperMarkedGauss N J z=immersionGaussMap (paperMarkedCover J) z)
    {K : ℂ} (nonzero : K≠0)
    (height : ∀ z∉(rhombicPeriodPair t ht).lattice,
      immersionComplexCoefficient (paperMarkedCover J) z 2=K*
        ((rhombicPeriodPair t ht).weierstrassP z-(rhombicPeriodPair t ht).weierstrassP a)) :
    ∃! J' : OnePoint M ≃ₜ PeriodTorus (rhombicPeriodPair t ht),
      (J'=J ∨ J'=J.trans (Homeomorph.neg _)) ∧ GaussZeroPoleData t a ht (paperMarkedGauss N J') := by
  let L:=rhombicPeriodPair t ht
  let p:=puncturedImmersionCoefficient L (paperMarkedCover J)
  let minus:=J.trans (Homeomorph.neg (PeriodTorus L))
  have hp:=hX.null_differential (fun _ hz=>rhombic_conj_mem ht hz)
  have same (z : ℂ) (hz : z∉L.lattice) : paperMarkedGauss N J z=nullGauss (p z) := by
    rw [actual z hz]
    change nullGauss (immersionComplexCoefficient (paperMarkedCover J) z)=nullGauss (p z)
    rw [show p z=immersionComplexCoefficient (paperMarkedCover J) z from puncturedImmersionCoefficient_eq hz]
  have zeroL (z : ℂ) (hz : z∈L.lattice) : p z=0:=by simp [p,puncturedImmersionCoefficient,hz]
  have form (z : ℂ) (hz : z∉L.lattice) : p z 2=K*(L.weierstrassP z-L.weierstrassP a) := by
    rw [show p z=immersionComplexCoefficient (paperMarkedCover J) z from puncturedImmersionCoefficient_eq hz]
    exact height z hz
  obtain ⟨b,data,unique⟩ := null_gauss_unique_marking_choice ht ha hp zeroL
    (fun _ hz j=>puncturedImmersionCoefficient_analyticAt hX hz j) nonzero form
  let mark : Bool → OnePoint M ≃ₜ PeriodTorus L:=fun b=>if b then minus else J
  have eq (b : Bool) (z : ℂ) (hz : z∉L.lattice) : paperMarkedGauss N (mark b) z=
      (if b then nullGauss (p (-z)) else nullGauss (p z)) := by
    cases b with
    | false => exact same z hz
    | true =>
      change paperMarkedGauss N minus z=nullGauss (p (-z))
      rw [show paperMarkedGauss N minus=(fun z=>paperMarkedGauss N J (-z)) from paper_marked_gauss_negative N J]
      exact same (-z) (by simpa using hz)
  have transferred : GaussZeroPoleData t a ht (paperMarkedGauss N (mark b)):=data.congr_off ha (eq b)
  refine ⟨mark b,⟨?_,transferred⟩,?_⟩
  · cases b with
    | false => exact Or.inl rfl
    | true => exact Or.inr rfl
  intro other hother
  rcases hother with ⟨rfl | rfl,ho⟩
  · have hf : GaussZeroPoleData t a ht (fun z=>if false then nullGauss (p (-z)) else nullGauss (p z)) :=
      ho.congr_off ha (fun z hz=>(eq false z hz).symm)
    have hb:=unique false hf
    rw [← hb]
    rfl
  · have ht' : GaussZeroPoleData t a ht (fun z=>if true then nullGauss (p (-z)) else nullGauss (p z)) :=
      ho.congr_off ha (fun z hz=>(eq true z hz).symm)
    have hb:=unique true ht'
    rw [← hb]
    rfl

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_marked_gauss_unique_choice
