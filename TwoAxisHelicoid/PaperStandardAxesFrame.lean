import TwoAxisHelicoid.PaperTwoAxesNormalization
import TwoAxisHelicoid.HorizontalLineCoordinates

/-! A genuine Euclidean frame places the two actual lines on the coordinate
axes. No pitch or asymptotic direction is selected by this normalization. -/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Matrix Set
open scoped ComplexConjugate

/-- The literal coordinate-axis normalization is available before an end
theorem. The only geometric hypotheses are the two complete orthogonal lines
and the defining properties of the actual paper surface. -/
theorem PaperSurface.orthogonal_lines_coordinate_frame (s : PaperSurface)
    (P Q V W : Fin 3 → ℝ) (vne : V ≠ 0) (wne : W ≠ 0)
    (orth : V ⬝ᵥ W = 0)
    (lv : ∀ r : ℝ, P + r • V ∈ range s.position)
    (lw : ∀ r : ℝ, Q + r • W ∈ range s.position) :
    ∃ F : HelicoidSpatialFrame,
      (∀ t : ℝ, (![t,0,0] : Fin 3 → ℝ)∈range (s.transport F).position) ∧
      (∀ t : ℝ, (![0,0,t] : Fin 3 → ℝ)∈range (s.transport F).position) := by
  obtain ⟨F,axesFor⟩ := s.orthogonal_lines_axes_frame P Q V W vne wne orth lv lw
  obtain ⟨axes,center,_⟩ := axesFor 1 one_ne_zero
  let c := axes.horizontalDirection
  have unit : ‖c‖=1 := axes.unit
  let R := unitVerticalRotation (conj c) (by simpa using unit)
  let G : HelicoidSpatialFrame := {
    linear := F.linear.trans R
    orthogonal := fun u v => (verticalRotation_preserves_dot
      (by simpa using unit : ‖conj c‖=1) (F.linear u) (F.linear v)).trans
        (F.orthogonal u v)
    offset := R F.offset }
  have coordinate (p : s.carrier) :
      (s.transport G).position p=R ((s.transport F).position p) := by
    change R F.offset+R (F.linear (s.position p))=R (F.offset+F.linear (s.position p))
    exact (map_add R _ _).symm
  refine ⟨G,?_,?_⟩
  · intro t
    obtain ⟨p,hp⟩ := axes.horizontal t
    refine ⟨p,?_⟩
    apply (coordinate p).trans
    rw [hp,center]
    have eq := lineAxisCoordinates_line c unit 0 t
    change verticalRotation (conj c) (0+t • ![c.re,c.im,0])=![t,0,0]
    change verticalRotation (conj c) ((0+t • ![c.re,c.im,0])-0)=![t,0,0] at eq
    simpa only [sub_zero] using eq
  · intro t
    obtain ⟨p,hp⟩ := axes.vertical t
    refine ⟨p,?_⟩
    apply (coordinate p).trans
    rw [hp]
    ext j
    fin_cases j <;> simp [R,unitVerticalRotation,verticalRotation_apply]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.PaperSurface.orthogonal_lines_coordinate_frame
