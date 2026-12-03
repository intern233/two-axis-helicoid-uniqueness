import TwoAxisHelicoid.PaperBlowdownPhysicalCylinderCones
import TwoAxisHelicoid.PaperRawBlowdownAxisSelection

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric Topology

theorem HasRegularHorizontalBlowdownsOn.mono {s : PaperSurface} {K L : Set E3}
    (h : HasRegularHorizontalBlowdownsOn s L) (sub : K⊆L) :
    HasRegularHorizontalBlowdownsOn s K := by
  intro a pos zero
  obtain ⟨φ,A,B,l,atlas,strict,lim,reg,miss,tilt⟩ := h a pos zero
  exact ⟨φ,A,B,l,atlas,strict,lim,reg,miss,fun x hx hk => tilt x hx (sub hk)⟩

theorem compactCylinderDirections_avoid_vertical_axis (C : ℝ) :
    compactCylinderDirections C ⊆ (blowdownCoordinateLine 2)ᶜ := by
  rw [blowdown_coordinate_line_names.2.2]
  rintro x ⟨sphere,band⟩ ⟨t,rfl⟩
  have proj : horizontalPhysicalProjection (coordinateToEuclidean (![0,0,t]: Fin 3→ℝ))=0 := by
    apply Complex.ext <;> rfl
  change |t|≤C*‖horizontalPhysicalProjection (coordinateToEuclidean (![0,0,t]: Fin 3→ℝ))‖ at band
  rw [proj,norm_zero,mul_zero] at band
  have eq : t=0 := abs_nonpos_iff.mp band
  subst t
  have z : coordinateToEuclidean (![0,0,0]:Fin 3→ℝ) = 0 := by
    apply PiLp.ext;intro i;fin_cases i <;> rfl
  change dist (coordinateToEuclidean (![0,0,0]:Fin 3→ℝ)) 0 = 1 at sphere
  rw [z,dist_self] at sphere
  exact zero_ne_one sphere

end TwoAxisHelicoid.Paper
