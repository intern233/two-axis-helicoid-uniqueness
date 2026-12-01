import TwoAxisHelicoid.PaperStandardPosition
import TwoAxisHelicoid.ExplicitMarkedReflections

/-! The actual centered model sends the full real and imaginary marked
circles onto the physical axes. These are equalities of complete images,
not just inclusions or symmetry assertions. -/

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set
open scoped ComplexConjugate
set_option maxHeartbeats 1200000

local notation "ht0" => certifiedClosedParameters.height_pos
local notation "ha0" => certifiedClosedParameters.abscissa_mem
local notation "hv0" => certifiedClosedParameters.vertical_closed
local notation "hh0" => certifiedClosedParameters.horizontal_closed

theorem X0global_two_axis : TwoAxisHarmonicConformalImmersion certifiedPeriodPair X0global :=
  centered_closed_primitive_two_axis_immersion ht0 ha0 one_ne_zero hv0 hh0

theorem X0global_periodic (z v : ℂ) (hv : v∈certifiedPeriodPair.lattice) :
    X0global (z+v)=X0global z := by
  unfold X0global
  rw [actualGlobalImmersion_add_lattice ht0 ha0 one_ne_zero hv0 hh0 z v hv]

theorem X0global_three_reflections {z : ℂ} (hz : z∉certifiedPeriodPair.lattice) :
    X0global (conj z)=![X0global z 0,-X0global z 1,-X0global z 2] ∧
    X0global (-conj z)=![-X0global z 0,-X0global z 1,X0global z 2] ∧
    X0global (-z)=![-X0global z 0,X0global z 1,-X0global z 2] := by
  have hc : conj z∉certifiedPeriodPair.lattice := by
    intro h
    have hh : conj (conj z)∈certifiedPeriodPair.lattice := rhombic_conj_mem ht0 h
    exact hz (by simpa only [Complex.conj_conj] using hh)
  refine ⟨X0global_two_axis.conjugation z hz,?_,X0global_two_axis.neg z hz⟩
  rw [X0global_two_axis.neg _ hc,X0global_two_axis.conjugation z hz]
  simp

def modelRealParameters : Set ℂ :=
  {z | z∉certifiedPeriodPair.lattice ∧ ∃ x : ℝ,z=(x:ℂ)}

def modelImaginaryParameters : Set ℂ :=
  {z | z∉certifiedPeriodPair.lattice ∧ ∃ y : ℝ,z=I*y}

theorem X0global_real_axis_image :
    (coordinateToEuclidean ∘ X0global) '' modelRealParameters=x1Axis := by
  have d := fun z (hz : z∉certifiedPeriodPair.lattice) =>
    ((actual_global_conformal_harmonic_immersion ht0 ha0 one_ne_zero hv0 hh0).2.2.2 z hz).1
  ext v
  constructor
  · rintro ⟨z,⟨hz,x,rfl⟩,rfl⟩
    rw [mem_x1Axis_iff]
    have h := (X0global_three_reflections hz).1
    rw [Complex.conj_ofReal] at h
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    change X0global (x:ℂ) 1= -X0global (x:ℂ) 1 at h1
    change X0global (x:ℂ) 2= -X0global (x:ℂ) 2 at h2
    change X0global (x:ℂ) 1=0 ∧ X0global (x:ℂ) 2=0
    constructor <;> linarith
  · rintro ⟨r,rfl⟩
    obtain ⟨x,hx,hval⟩ := actual_primitive_horizontal_coordinate_surjective ht0 ha0 one_ne_zero d
      (Set.mem_univ (r+modelA 1 0))
    have hline := actual_primitive_horizontal_line ht0 d hx
    refine ⟨(x:ℂ),⟨real_not_mem_rhombic_lattice_of_pos ht0 hx.1 hx.2,x,rfl⟩,?_⟩
    apply congrArg coordinateToEuclidean
    ext j
    fin_cases j
    · change modelA x 0-modelA 1 0=r
      linarith
    · change modelA x 1-modelA 1 1=0
      exact sub_eq_zero.mpr hline.1
    · change modelA x 2-modelA 1 2=0
      exact sub_eq_zero.mpr hline.2

theorem X0global_imaginary_axis_image :
    (coordinateToEuclidean ∘ X0global) '' modelImaginaryParameters=x3Axis := by
  have d := fun z (hz : z∉certifiedPeriodPair.lattice) =>
    ((actual_global_conformal_harmonic_immersion ht0 ha0 one_ne_zero hv0 hh0).2.2.2 z hz).1
  ext v
  constructor
  · rintro ⟨z,⟨hz,y,rfl⟩,rfl⟩
    rw [mem_x3Axis_iff]
    have h := (X0global_three_reflections hz).2.1
    have hi : -conj (I*(y:ℂ))=I*y := by simp
    rw [hi] at h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    change X0global (I*y) 0= -X0global (I*y) 0 at h0
    change X0global (I*y) 1= -X0global (I*y) 1 at h1
    change X0global (I*y) 0=0 ∧ X0global (I*y) 1=0
    constructor <;> linarith
  · rintro ⟨r,rfl⟩
    obtain ⟨y,hy,hval⟩ := actual_primitive_vertical_coordinate_surjective ht0 ha0 one_ne_zero d
      (Set.mem_univ (r+modelA 1 2))
    have hline := actual_primitive_vertical_line ht0 d hy
    let w : ℂ := I*(y-t0)
    have hwadd : w+certifiedPeriodPair.ω₂=1+I*y := by
      dsimp [w,certifiedPeriodPair,rhombicPeriodPair]
      ring
    have hn : w∉certifiedPeriodPair.lattice := by
      intro hw
      have h := certifiedPeriodPair.lattice.add_mem hw certifiedPeriodPair.ω₂_mem_lattice
      rw [hwadd] at h
      exact rhombic_vertical_axis_not_mem ht0 hy h
    have he : X0global w=X0global (1+I*y) := by
      rw [← hwadd,X0global_periodic _ _ certifiedPeriodPair.ω₂_mem_lattice]
    refine ⟨w,⟨hn,y-t0,by dsimp [w];push_cast;ring⟩,?_⟩
    change coordinateToEuclidean (X0global w)=_
    rw [he]
    apply congrArg coordinateToEuclidean
    ext j
    fin_cases j
    · change modelA (1+I*y) 0-modelA 1 0=0
      exact sub_eq_zero.mpr hline.1
    · change modelA (1+I*y) 1-modelA 1 1=0
      exact sub_eq_zero.mpr hline.2
    · change modelA (1+I*y) 2-modelA 1 2=r
      linarith

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.X0global_three_reflections
#print axioms TwoAxisHelicoid.Paper.X0global_real_axis_image
#print axioms TwoAxisHelicoid.Paper.X0global_imaginary_axis_image
