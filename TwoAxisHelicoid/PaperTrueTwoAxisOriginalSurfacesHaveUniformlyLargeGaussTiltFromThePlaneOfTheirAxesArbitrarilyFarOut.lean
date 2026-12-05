import TwoAxisHelicoid.PaperFlatOriginalMaterialNormalsNearAPointReachItsPhysicalNormalAxisAtControlledDistance
import TwoAxisHelicoid.PaperThePhysicalProjectionOntoThePlaneOfTheAxesUsesTheFirstAndThirdCoordinates
import TwoAxisHelicoid.RawPerpendicularAxis
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function InnerProductSpace Complex
open scoped Topology RealInnerProductSpace
/-- Every distant-scale cutoff admits an actual material point whose normal
stays quantitatively away from both possible normals to the plane of the
two axes. This uses only the two physical lines and embeddedness. -/
theorem the_original_gauss_field_escapes_both_poles_of_the_plane_of_the_two_actual_axes_at_every_distance
    (s:PaperSurface)(horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N):
    let X:=coordinateToEuclidean ∘ s.position
    ∀K:ℝ,∃p:s.carrier,K≤‖X p‖ ∧ 1/4≤‖N (X p)-e2‖ ∧ 1/4≤‖N (X p)+e2‖:=by
  intro X K
  by_contra! flat
  have cone(p:s.carrier)(far:K≤‖X p‖):‖N (X p)-e2‖<1/4 ∨ ‖N (X p)+e2‖<1/4:=by
    by_cases near:‖N (X p)-e2‖<1/4
    · exact Or.inl near
    · exact Or.inr (flat p far (le_of_not_gt near))
  obtain ⟨a,ap,three⟩:=third_axis_intersection_exactly_three s horizontal vertical
  obtain ⟨R,Rp,obst⟩:=raw_large_cylinder_about_third_axis_has_boundary_or_vertical_tangent s horizontal vertical
  let r:=max R K+2
  have Rr:R<r:=by dsimp only [r];linarith only [le_max_left R K]
  have Kr:K<r:=by dsimp only [r];linarith only [le_max_right R K]
  have rp:0<r:=Rp.trans_lt Rr
  let B:=r+1
  have Bp:0<B:=by dsimp [B];linarith
  let H:=max (K+4*B) (a+r)+2
  have Hp:0<H:=by dsimp only [H];linarith only [le_max_right (K+4*B) (a+r),rp,ap]
  have Aroom:a+r<H:=by dsimp only [H];linarith only [le_max_right (K+4*B) (a+r)]
  have Kroom:K+4*B<H:=by dsimp only [H];linarith only [le_max_left (K+4*B) (a+r)]
  obtain ⟨v,pr,bad⟩:=obst r Rr H Hp normal
  obtain ⟨p,pv⟩:=v.property
  change X p=(v:E3) at pv
  rw [←pv] at pr bad
  have pm:‖fixedNormalProjection e2 (X p)‖=r:=(the_unit_second_axis_measures_exactly_the_middle_coordinate _).2.2.2.1.trans pr
  have kp:K≤‖X p‖:=Kr.le.trans (pm ▸ (the_unit_second_axis_measures_exactly_the_middle_coordinate _).2.2.2.2.1)
  have height:|(X p) 1|=H:=by
    rcases bad with eq|tang
    · exact eq
    · rcases cone p kp with near|near
      · have b:|(N (X p)-e2) 1|<1/4:=(the_unit_second_axis_measures_exactly_the_middle_coordinate _).2.2.2.2.2.trans_lt near
        change |N (X p) 1-1|<1/4 at b
        rw [tang.2] at b;norm_num at b
      · have b:|(N (X p)+e2) 1|<1/4:=(the_unit_second_axis_measures_exactly_the_middle_coordinate _).2.2.2.2.2.trans_lt near
        change |N (X p) 1+1|<1/4 at b
        rw [tang.2] at b;norm_num at b
  have hnorm:H≤‖X p‖:=height ▸ (the_unit_second_axis_measures_exactly_the_middle_coordinate _).2.2.2.2.2
  have around(q:s.carrier)(d:dist (X q) (X p)<4*B):‖N (X q)-e2‖<1/4 ∨ ‖N (X q)+e2‖<1/4:=by
    apply cone
    have tri:=dist_triangle (X p) (X q) (0:E3)
    rw [dist_zero_right,dist_zero_right,dist_comm (X p) (X q)] at tri
    linarith
  have unit:‖e2‖=1:=(the_unit_second_axis_measures_exactly_the_middle_coordinate (0:E3)).1
  obtain ⟨q,project,drift⟩:=a_flat_original_ball_reaches_its_normal_axis_with_controlled_change_of_true_height s normal p unit Bp
    (pm ▸ (show r<B by dsimp [B];linarith)) around
  have vec:coordinateToEuclidean ![(X q) 0,0,(X q) 2]=(0:E3):=((the_unit_second_axis_measures_exactly_the_middle_coordinate _).2.2.1).symm.trans project
  have z0:(X q) 0=0:=congrArg (fun w:E3=>w 0) vec
  have z2:(X q) 2=0:=congrArg (fun w:E3=>w 2) vec
  have eq:s.position q=![0,(X q) 1,0]:=by
    ext j
    fin_cases j
    · exact z0
    · rfl
    · exact z2
  have cap:|(X q) 1|≤a:=by
    rcases (three _).mp ⟨q,eq⟩ with h|h|h
    · rw [h,abs_zero];exact ap.le
    · rw [h,abs_of_pos ap]
    · rw [h,abs_neg,abs_of_pos ap]
  rw [(the_unit_second_axis_measures_exactly_the_middle_coordinate _).2.1,pm] at drift
  change |(X q) 1-(X p) 1|≤r at drift
  have tri:=abs_sub_le ((X p) 1) ((X q) 1) 0
  rw [sub_zero,sub_zero,abs_sub_comm ((X p) 1) ((X q) 1),height] at tri
  linarith
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_original_gauss_field_escapes_both_poles_of_the_plane_of_the_two_actual_axes_at_every_distance
