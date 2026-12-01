import TwoAxisHelicoid.PiecewiseComplexPeriods
import TwoAxisHelicoid.PuncturedDiskPolygon

/-! Finite polygonal paths are actual piecewise C1 paths. In particular
the punctured lattice plane admits such a path between any two points. -/

noncomputable section
namespace TwoAxisHelicoid
open Complex Set

def ComplexPeriodArc.line {Ω : Set ℂ} (x y : ℂ)
    (h : ∀ s : ℝ, s∈Icc 0 1 → AffineMap.lineMap (k := ℝ) x y s∈Ω) :
    ComplexPeriodArc Ω where
  left := 0
  right := 1
  ordered := zero_le_one
  curve := AffineMap.lineMap (k := ℝ) x y
  velocity := fun _ => y-x
  stays := h
  continuous_curve := AffineMap.lineMap_continuous.continuousOn
  continuous_velocity := continuousOn_const
  derivative := fun _ _ => AffineMap.hasDerivAt_lineMap

def PlanePolygon.toPiecewise {Ω : Set ℂ} {x y : ℂ} (p : PlanePolygon Ω x y) :
    PiecewiseComplexPath Ω x y := by
  induction p with
  | refl z hz => exact .refl z hz
  | step x y h =>
      simpa only [ComplexPeriodArc.line,AffineMap.lineMap_apply_zero,
        AffineMap.lineMap_apply_one] using PiecewiseComplexPath.arc (ComplexPeriodArc.line x y h)
  | trans p q hp hq => exact hp.trans hq

theorem piecewise_complex_path_exists {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hconn : IsPreconnected Ω) {x y : ℂ} (hx : x∈Ω) (hy : y∈Ω) :
    Nonempty (PiecewiseComplexPath Ω x y) := by
  obtain ⟨p⟩ := planePolygon_exists hΩ hconn hx hy
  exact ⟨p.toPiecewise⟩

theorem lattice_complement_piecewise_path_exists (L : PeriodPair) {x y : ℂ}
    (hx : x∉L.lattice) (hy : y∉L.lattice) :
    Nonempty (PiecewiseComplexPath L.latticeᶜ x y) := by
  have hc : (L.lattice : Set ℂ).Countable := countable_of_Lindelof_of_discrete (X := L.lattice)
  apply piecewise_complex_path_exists L.isClosed_lattice.isOpen_compl
    (hc.isConnected_compl_of_one_lt_rank ?_).isPreconnected hx hy
  rw [← Module.finrank_eq_rank,Complex.finrank_real_complex]
  norm_num

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.lattice_complement_piecewise_path_exists
