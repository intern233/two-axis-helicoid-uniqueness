import TwoAxisHelicoid.PaperSphereMarking
import TwoAxisHelicoid.PaperStandardPosition

/-! Theorem 1.5(2) with the actual sphere-valued Gauss map, including
both its zeros and its poles. No extra geometric input is introduced. -/

namespace TwoAxisHelicoid.Paper

theorem theorem_1_5_part_2_sphere : Theorem15Part2Sphere :=
  theorem15Part2_iff_sphere.mp theorem_1_5_part_2

end TwoAxisHelicoid.Paper

#print axioms TwoAxisHelicoid.Paper.theorem_1_5_part_2_sphere
