import TwoAxisHelicoid.PaperUnorientedFlatnessInAnOriginalBallYieldsAnActualSmallHeightProjectionDisk
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function InnerProductSpace
open scoped Topology RealInnerProductSpace unitInterval
/-- A disk over a specified physical plane can be lifted from each individual
sheet independently of its chosen normal sign. -/
theorem each_original_material_sheet_in_a_ball_of_small_tilt_has_an_unoriented_projection_disk
    (s:PaperSurface)(N:s.carrier→E3)(nc:Continuous N)(unit:∀q,‖N q‖=1)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    (p:s.carrier){m:E3}(mu:‖m‖=1){r η:ℝ}(rp:0<r)(sp:η≤1/4)
    (cone:∀q:s.carrier,dist (coordinateToEuclidean (s.position q)) (coordinateToEuclidean (s.position p))<4*r →
      ‖N q-m‖<η ∨ ‖N q+m‖<η):
    let X:=coordinateToEuclidean ∘ s.position
    ∃F:E3→s.carrier,F 0=p ∧ ContinuousOn F (ball 0 r) ∧
      ∀u∈ball (0:E3) r,inner ℝ u m=0 →
        fixedNormalProjection m (X (F u)-X p)=u ∧
        |inner ℝ m (X (F u)-X p)|≤4*η*‖u‖:=by
  intro X
  have center:=cone p (by simpa only [dist_self] using mul_pos (by norm_num : (0:ℝ)<4) rp)
  rcases center with anchor|other
  · exact a_physical_ball_with_small_unoriented_tilt_carries_a_genuine_projection_disk_at_its_mark s N nc unit orth p mu rp sp anchor cone
  have minus:‖-m‖=1:=by rw [norm_neg,mu]
  have anchor:‖N p-(-m)‖<η:=by simpa only [sub_neg_eq_add] using other
  have rev(q:s.carrier)(near:dist (X q) (X p)<4*r):‖N q-(-m)‖<η ∨ ‖N q+(-m)‖<η:=by
    simpa only [sub_neg_eq_add,←sub_eq_add_neg] using (cone q near).symm
  obtain ⟨F,start,cont,disk⟩:=a_physical_ball_with_small_unoriented_tilt_carries_a_genuine_projection_disk_at_its_mark s N nc unit orth p minus rp sp anchor rev
  refine ⟨F,start,cont,?_⟩
  intro u hu tang
  have h:=disk u hu (by simp only [inner_neg_right,tang,neg_zero])
  have eq(z:SurfaceEuclideanSpace):fixedNormalProjection (-m) z=fixedNormalProjection m z:=by
    simp only [fixedNormalProjection_apply,projectedTangentVelocity,inner_neg_right,neg_smul,smul_neg,neg_neg]
  simpa only [X,Function.comp_apply,eq,inner_neg_left,abs_neg] using h
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.each_original_material_sheet_in_a_ball_of_small_tilt_has_an_unoriented_projection_disk
