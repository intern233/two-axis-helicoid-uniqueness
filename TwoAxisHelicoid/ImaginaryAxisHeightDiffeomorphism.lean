import TwoAxisHelicoid.ExplicitEmbeddedAxes
import TwoAxisHelicoid.HarmonicIntegerCoordinateData
import TwoAxisHelicoid.IntegerAxisGaussPhase
import TwoAxisHelicoid.AnalyticOpenInverse
import Mathlib.Analysis.Complex.Harmonic.Analytic

/-! The literal imaginary-axis parameter interval, with a constructed
smooth inverse for its actual height coordinate. -/
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter
open scoped Topology ContDiff
set_option maxHeartbeats 2000000

theorem actual_imaginary_axis_height_diffeomorphism {t a c:ℝ}
    (ht:0<t) (ha:a∈Ioo (0:ℝ) 1) (hc:c≠0) {X:ℂ → Fin 3 → ℝ}
    (hX:TwoAxisHarmonicConformalImmersion (rhombicPeriodPair t ht) X)
    (d:HasTwoAxisHelicoidCoordinateDifferential X t a c ht) :
    (∀ y∈Ioo (0:ℝ) (2*t),
      HasDerivAt (fun u:ℝ=>X (I*u) 2) (I*coordinateData t a c ht (I*y) 2).re y ∧
        (I*coordinateData t a c ht (I*y) 2).re≠0) ∧
    ∃ g:ℝ → ℝ,(∀ s,g s∈Ioo (0:ℝ) (2*t) ∧ X (I*g s) 2=s) ∧
      (∀ y∈Ioo (0:ℝ) (2*t),g (X (I*y) 2)=y) ∧
      ContDiffOn ℝ ∞ (fun y:ℝ=>X (I*y) 2) (Ioo 0 (2*t)) ∧ ContDiff ℝ ∞ g := by
  let L:=rhombicPeriodPair t ht
  have off (y:ℝ) (hy:y∈Ioo (0:ℝ) (2*t)):I*(y:ℂ)∉L.lattice:=
    (integerAxis_regular_points ht ha hy).1
  have trans:L.ω₁-L.ω₂∈L.lattice:=L.lattice.sub_mem L.ω₁_mem_lattice L.ω₂_mem_lattice
  have shift (y:ℝ):I*(y:ℂ)+(L.ω₁-L.ω₂)=1+I*(y-t:ℝ):=by
    dsimp [L,rhombicPeriodPair]
    push_cast
    ring
  have eq (y:ℝ) (hy:y∈Ioo (0:ℝ) (2*t)):X (I*y)=X (1+I*(y-t:ℝ)):=by
    rw [← shift]
    exact (hX.periodic _ (off y hy) _ trans).symm
  have translated (y:ℝ) (hy:y∈Ioo (0:ℝ) (2*t)):y-t∈Ioo (-t) t:=⟨by linarith [hy.1],by linarith [hy.2]⟩
  have derivative (y:ℝ) (hy:y∈Ioo (0:ℝ) (2*t)):
      HasDerivAt (fun u:ℝ=>X (I*u) 2) (I*coordinateData t a c ht (I*y) 2).re y:=by
    have path:HasDerivAt (fun u:ℝ=>I*(u:ℂ)) I y:=by
      simpa only [id_eq,Complex.ofReal_one,mul_one] using ((hasDerivAt_id y).ofReal_comp).const_mul I
    exact (actual_coordinate_primitive_component ht d (off y hy) 2).comp_hasDerivAt y path
  have regular (y:ℝ) (hy:y∈Ioo (0:ℝ) (2*t)):(I*coordinateData t a c ht (I*y) 2).re≠0:=by
    have e:=coordinateData_add_lattice (a:=a) (c:=c) ht (I*y) ⟨L.ω₁-L.ω₂,trans⟩
    change coordinateData t a c ht (I*y+(L.ω₁-L.ω₂))=coordinateData t a c ht (I*y) at e
    rw [shift] at e
    rw [← e]
    exact coordinateData_vertical_axis_regular ht ha hc (translated y hy)
  have bj:= (actual_axes_coordinates_bijective ht ha hc d).2
  have bij:BijOn (fun y:ℝ=>X (I*y) 2) (Ioo 0 (2*t)) univ:=by
    refine ⟨mapsTo_univ _ _,?_,?_⟩
    · intro y hy w hw same
      change X (I*y) 2=X (I*w) 2 at same
      rw [eq y hy,eq w hw] at same
      have h:=bj.injOn (translated y hy) (translated w hw) same
      linarith
    · intro s hs
      obtain ⟨y,hy,ey⟩:=bj.surjOn hs
      have hy':y+t∈Ioo (0:ℝ) (2*t):=⟨by linarith [hy.1],by linarith [hy.2]⟩
      refine ⟨y+t,hy',?_⟩
      change X (I*(y+t:ℝ)) 2=s
      rw [eq _ hy',add_sub_cancel_right]
      exact ey
  have analytic:AnalyticOnNhd ℝ (fun y:ℝ=>X (I*y) 2) (Ioo 0 (2*t)):=by
    intro y hy
    have path:AnalyticAt ℝ (fun u:ℝ=>I*(u:ℂ)) y:=
      analyticAt_const.mul (Complex.ofRealCLM.analyticAt y)
    exact (_root_.HarmonicAt.analyticAt (hX.harmonic _ (off y hy) 2)).comp
      (f:=fun u:ℝ=>I*(u:ℂ)) path
  exact ⟨fun y hy=>⟨derivative y hy,regular y hy⟩,
    analytic_open_bijection_smooth_inverse isOpen_Ioo bij analytic
      (fun y hy=>(derivative y hy).deriv.symm ▸ regular y hy)⟩

theorem harmonic_imaginary_axis_center {t a:ℝ} (ht:0<t)
    (ha:a∈Ioo (0:ℝ) 1) {X:ℂ → Fin 3 → ℝ}
    (hX:TwoAxisHarmonicConformalImmersion (rhombicPeriodPair t ht) X) (center:X 1=0) :
    (∀ y∈Ioo (0:ℝ) (2*t),I*(y:ℂ)∉(rhombicPeriodPair t ht).lattice ∧ X (I*y)=![0,0,X (I*y) 2]) ∧
    X (I*t)=0 := by
  let L:=rhombicPeriodPair t ht
  refine ⟨?_,?_⟩
  · intro y hy
    have off:=(integerAxis_regular_points ht ha hy).1
    obtain ⟨zero,one⟩:=hX.vertical_axis_zero off (by simp)
    refine ⟨off,?_⟩
    ext j
    fin_cases j <;> simp [zero,one]
  · have off:(1:ℂ)∉L.lattice:=real_not_mem_rhombic_lattice_of_pos ht (by norm_num) (by norm_num)
    have e:=hX.periodic 1 off (L.ω₂-L.ω₁) (L.lattice.sub_mem L.ω₂_mem_lattice L.ω₁_mem_lattice)
    have point:(1:ℂ)+(L.ω₂-L.ω₁)=I*t:=by dsimp [L,rhombicPeriodPair];ring
    simpa only [point,center] using e

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.actual_imaginary_axis_height_diffeomorphism
#print axioms TwoAxisHelicoid.harmonic_imaginary_axis_center
