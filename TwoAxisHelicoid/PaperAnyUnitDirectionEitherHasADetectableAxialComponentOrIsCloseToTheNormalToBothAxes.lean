import TwoAxisHelicoid.PaperTrueTwoAxisOriginalSurfacesHaveUniformlyLargeGaussTiltFromThePlaneOfTheirAxesArbitrarilyFarOut
import TwoAxisHelicoid.PaperStereographicGauss
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function InnerProductSpace Complex
open scoped Topology RealInnerProductSpace
theorem every_unit_direction_with_small_axial_components_is_close_to_one_normal_of_the_axes_plane
    (n:E3)(unit:‖n‖=1)(a:|n 0|≤1/32)(b:|n 2|≤1/32):
    ‖n-e2‖≤1/8 ∨ ‖n+e2‖≤1/8:=by
  have q:=unit_normal_coordinate_sq unit
  have x:(n 0)^2≤(1/32:ℝ)^2:=(sq_le_sq).mpr (by simpa only [abs_of_nonneg (by norm_num : (0:ℝ)≤1/32)] using a)
  have z:(n 2)^2≤(1/32:ℝ)^2:=(sq_le_sq).mpr (by simpa only [abs_of_nonneg (by norm_num : (0:ℝ)≤1/32)] using b)
  by_cases pos:0≤n 1
  · left
    have c:(127/128:ℝ)≤n 1:=by
      by_contra! low
      nlinarith only [q,x,z,mul_pos (sub_pos.mpr low) (show 0<(127/128:ℝ)+n 1 by linarith)]
    have proj:=EuclideanSpace.real_norm_sq_eq (n-e2)
    rw [Fin.sum_univ_three] at proj
    change ‖n-e2‖^2=(n 0-0)^2+(n 1-1)^2+(n 2-0)^2 at proj
    nlinarith only [q,c,proj,sq_nonneg (‖n-e2‖-1/8)]
  · right
    have c:n 1≤(-127/128:ℝ):=by
      by_contra! high
      nlinarith only [q,x,z,mul_pos (show 0<n 1+127/128 by linarith) (show 0<(127/128:ℝ)-n 1 by linarith)]
    have proj:=EuclideanSpace.real_norm_sq_eq (n+e2)
    rw [Fin.sum_univ_three] at proj
    change ‖n+e2‖^2=(n 0+0)^2+(n 1+1)^2+(n 2+0)^2 at proj
    nlinarith only [q,c,proj,sq_nonneg (‖n+e2‖-1/8)]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_unit_direction_with_small_axial_components_is_close_to_one_normal_of_the_axes_plane
