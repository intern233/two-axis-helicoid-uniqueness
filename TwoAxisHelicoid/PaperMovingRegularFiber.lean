import TwoAxisHelicoid.PaperCollaredCurveSingularIntersection

/-! Moving the selected cut value along the target circle preserves the actual
homology character, and moves its geometric fiber to the corresponding parallel. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology CategoryTheory
open scoped Topology ContDiff Manifold

def spinShiftCircleMap {X : Type} [TopologicalSpace X] (v : C(X,OrientationCircle)) (r : ℝ) : C(X,OrientationCircle) :=
  ⟨fun x=>v x-(r:OrientationCircle),v.continuous.sub continuous_const⟩

theorem shifted_circle_degree_character (u : C(OrientationCircle,OrientationCircle)) (r : ℝ) :
    spinOrientationDegreeCharacter (geometricCircleHomologyClass (spinShiftCircleMap u r))=
      spinOrientationDegreeCharacter (geometricCircleHomologyClass u) := by
  obtain ⟨n,F,cf,proj,per⟩ := orientationCircle_degree_exists u.continuous
  have dg : HasOrientationCircleDegree (spinShiftCircleMap u r) n := by
    refine ⟨fun t=>F t-r,cf.sub continuous_const,fun t=>?_,fun t=>?_⟩
    · change ((F t-r:ℝ):OrientationCircle)=_
      rw [AddCircle.coe_sub,proj]
      rfl
    · change F (t+1)-r=F t-r+(n:ℝ)
      rw [per]
      ring
  rw [spinOrientationDegreeCharacter_apply _ dg,spinOrientationDegreeCharacter_apply u (show HasOrientationCircleDegree u n from ⟨F,cf,proj,per⟩)]

theorem spinCollarCutCoordinate_eq_slice {r s : ℝ} (hs : s∈Ioo (-1:ℝ) 1) :
    spinCollarCutCoordinate r=((s/2:ℝ):OrientationCircle) ↔ r=s := by
  let R := max (-1:ℝ) (min 1 r)
  have low : -1≤R := le_max_left ..
  have high : R≤1 := max_le (by norm_num) (min_le_left ..)
  constructor
  · intro h
    have modulo : ((R/2-s/2:ℝ):OrientationCircle)=0 := by rw [AddCircle.coe_sub];exact sub_eq_zero.mpr h
    obtain ⟨k,hk⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).mp modulo
    simp only [zsmul_eq_mul,mul_one] at hk
    have lk : (-1:ℤ)<k := by exact_mod_cast (show (-1:ℝ)<k by linarith [hs.2])
    have uk : k<(1:ℤ) := by exact_mod_cast (show (k:ℝ)<1 by linarith [hs.1])
    have kz : k=0 := by omega
    rw [kz,Int.cast_zero] at hk
    have e : R=s := by linarith
    by_cases rm : r≤ -1
    · have eq : R= -1 := max_eq_left (le_trans (min_le_right ..) rm)
      exact (hs.1.ne (eq.symm.trans e)).elim
    by_cases rg : 1≤r
    · have eq : R=1 := by simp [R,min_eq_left rg]
      exact (hs.2.ne' (eq.symm.trans e)).elim
    simpa [R,min_eq_right (le_of_not_ge rg),max_eq_right (le_of_not_ge rm)] using e
  · rintro rfl
    simp [spinCollarCutCoordinate,min_eq_right hs.2.le,max_eq_right hs.1.le]

variable {Y : Type} [TopologicalSpace Y] [T2Space Y]
variable {u : C(OrientationCircle,Y)} (K : SpinAnnularCollar u)

omit [T2Space Y] in
def SpinAnnularCollar.parallel (s : ℝ) (hs : s∈Icc (-1:ℝ) 1) : C(OrientationCircle,Y) :=
  ⟨fun t=>K.chart (t,s),continuous_iff_continuousAt.mpr (fun _t=>
    (K.chart.continuousAt (K.source ⟨mem_univ _,hs⟩)).comp (continuousAt_id.prodMk continuousAt_const))⟩

omit [T2Space Y] in
theorem SpinAnnularCollar.parallel_injective (s : ℝ) (hs : s∈Icc (-1:ℝ) 1) :
    Function.Injective (K.parallel s hs) := by
  intro t r eq
  exact congrArg Prod.fst (K.chart.injOn (K.source ⟨mem_univ t,hs⟩) (K.source ⟨mem_univ r,hs⟩) eq)

theorem SpinAnnularCollar.shifted_cut_fiber (s : ℝ) (hs : s∈Ioo (-1:ℝ) 1) :
    (spinShiftCircleMap K.cut (s/2)) ⁻¹' {0}=range (K.parallel s ⟨hs.1.le,hs.2.le⟩) := by
  ext z
  change K.cut z-((s/2:ℝ):OrientationCircle)=0 ↔ _
  rw [sub_eq_zero]
  constructor
  · intro h
    by_cases m : z∈K.chart.target
    · have cc : spinCollarCutCoordinate (K.chart.symm z).2=((s/2:ℝ):OrientationCircle) := by simpa [SpinAnnularCollar.cut,SpinAnnularCollar.cutFun,m] using h
      have coord := (spinCollarCutCoordinate_eq_slice hs).mp cc
      refine ⟨(K.chart.symm z).1,?_⟩
      change K.chart ((K.chart.symm z).1,s)=z
      rw [←coord,Prod.mk.eta,K.chart.right_inv m]
    · have cc : spinCollarCutCoordinate 1=((s/2:ℝ):OrientationCircle) := by
        simpa [SpinAnnularCollar.cut,SpinAnnularCollar.cutFun,m,spinCollarCutCoordinate] using h
      exact (hs.2.ne' ((spinCollarCutCoordinate_eq_slice hs).mp cc)).elim
  · rintro ⟨t,rfl⟩
    have m : (t,s)∈K.chart.source := K.source ⟨mem_univ _,⟨hs.1.le,hs.2.le⟩⟩
    change K.cutFun (K.chart (t,s))=_
    rw [SpinAnnularCollar.cutFun,ite_eq_left (K.chart.map_source m),K.chart.left_inv m]
    exact (spinCollarCutCoordinate_eq_slice hs).mpr rfl

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinAnnularCollar.shifted_cut_fiber
