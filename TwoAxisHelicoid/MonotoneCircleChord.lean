import TwoAxisHelicoid.CircleChordSigns
import Mathlib.Topology.Order.IntermediateValue

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Complex Real Metric Function

/-- A weakly increasing once-around circle phase pulls two boundary
sign arcs back to two sign arcs. Constant phase intervals are allowed.
The separating source chord is constructed from actual preimages. -/
theorem monotone_circle_phase_has_separating_chord
    {ψ : ℝ → ℝ} (continuousψ : Continuous ψ) (monotone : Monotone ψ)
    (onto : Surjective ψ) (period : ∀ θ,ψ (θ+2*Real.pi)=ψ θ+2*Real.pi)
    {A B : ℝ} (ordered : A<B) (width : B<A+2*Real.pi)
    {h : ℂ → ℝ}
    (boundary : ∀ θ,h (circleMap 0 1 θ)=circleChordHeight A B (ψ θ)) :
    ∃ (L : ℂ →L[ℝ] ℝ) (c : ℝ),
      (∀ z∈sphere (0:ℂ) 1,0≤h z*(L z-c)) ∧
      (∃ z∈sphere (0:ℂ) 1,0<h z*(L z-c)) := by
  obtain ⟨a,atA⟩ := onto A
  have last : ψ (a+2*Real.pi)=A+2*Real.pi := by rw [period,atA]
  obtain ⟨b,hb,atB⟩ := intermediate_value_Icc (by linarith [Real.pi_pos] : a≤a+2*Real.pi)
    continuousψ.continuousOn (show B∈Icc (ψ a) (ψ (a+2*Real.pi)) by
      rw [atA,last];exact ⟨ordered.le,width.le⟩)
  have ab : a<b := by
    by_contra bad
    have same : b=a := le_antisymm (le_of_not_gt bad) hb.1
    rw [same,atA] at atB
    exact ordered.ne atB
  have bLast : b<a+2*Real.pi := by
    by_contra bad
    have same : b=a+2*Real.pi := le_antisymm hb.2 (le_of_not_gt bad)
    rw [same,last] at atB
    exact width.ne atB.symm
  have common (θ : ℝ) (hθ : θ∈Icc a (a+2*Real.pi)) :
      0≤circleChordHeight A B (ψ θ)*circleChordHeight a b θ := by
    by_cases before : θ≤b
    · have image : ψ θ∈Icc A B := by
        constructor
        · rw [←atA];exact monotone hθ.1
        · rw [←atB];exact monotone before
      exact mul_nonneg (circle_chord_height_nonnegative width image)
        (circle_chord_height_nonnegative bLast ⟨hθ.1,before⟩)
    · have image : ψ θ∈Icc B (A+2*Real.pi) := by
        constructor
        · rw [←atB];exact monotone (le_of_not_ge before)
        · rw [←last];exact monotone hθ.2
      exact mul_nonneg_of_nonpos_of_nonpos
        (circle_chord_height_nonpositive ordered image)
        (circle_chord_height_nonpositive ab ⟨le_of_not_ge before,hθ.2⟩)
  refine ⟨circleChordLinear a b,Real.cos ((b-a)/2),?_,?_⟩
  · intro z hz
    have image : circleMap 0 1 '' Ioc a (a+2*Real.pi)=sphere (0:ℂ) 1 := by
      rw [(periodic_circleMap 0 1).image_Ioc Real.two_pi_pos a,range_circleMap,abs_one]
    rw [←image] at hz
    obtain ⟨θ,hθ,rfl⟩ := hz
    rw [boundary,circle_chord_linear_circle]
    exact common θ (Ioc_subset_Icc_self hθ)
  · obtain ⟨θ,hθ,mid⟩ := intermediate_value_Icc ab.le continuousψ.continuousOn
      (show (A+B)/2∈Icc (ψ a) (ψ b) by rw [atA,atB];constructor <;> linarith)
    have interior : θ∈Ioo a b := by
      constructor
      · by_contra bad
        have same : θ=a := le_antisymm (le_of_not_gt bad) hθ.1
        rw [same,atA] at mid
        linarith
      · by_contra bad
        have same : θ=b := le_antisymm hθ.2 (le_of_not_gt bad)
        rw [same,atB] at mid
        linarith
    refine ⟨circleMap 0 1 θ,?_,?_⟩
    · have member : circleMap 0 1 θ∈range (circleMap 0 1) := mem_range_self _
      simpa only [range_circleMap,abs_one] using member
    · rw [boundary,circle_chord_linear_circle,mid]
      exact mul_pos (circle_chord_height_positive width ⟨by linarith,by linarith⟩)
        (circle_chord_height_positive bLast interior)

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.monotone_circle_phase_has_separating_chord
