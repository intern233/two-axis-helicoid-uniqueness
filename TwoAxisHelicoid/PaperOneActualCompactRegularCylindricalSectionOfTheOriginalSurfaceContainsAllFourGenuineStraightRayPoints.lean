import TwoAxisHelicoid.PaperTwoCommutingPhysicalHalfTurnsOnACompactCircularSectionForceAllFourAxialIntersectionsOntoOneComponent
import TwoAxisHelicoid.PaperThePhysicalTwoAxisProjectionCylinderCarriesTheTrueCartesianHalfTurnsOnEveryMaterialPoint
import TwoAxisHelicoid.CompactRegularLevelCircle
import TwoAxisHelicoid.EmbeddedTorusAxesNormalization
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function Complex InnerProductSpace Matrix
open scoped Topology RealInnerProductSpace ContDiff Matrix
/-- On a positive cylinder every compact regular component containing the
positive horizontal ray point contains the other three genuine ray points
of the two given physical straight lines. -/
theorem the_actual_compact_regular_cylinder_circle_through_the_positive_horizontal_ray_contains_all_four_axial_points
    (s:PaperSurface)(horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position){r:ℝ}(rp:0<r):
    let T:={p:s.carrier // ‖physicalTwoAxisPlaneProjection s p‖=r}
    ∀p:T,s.position p.1=![r,0,0] →
      (∀q∈connectedComponent p,∃e:OpenPartialHomeomorph T ℝ,q∈e.source) →
      IsCompact (connectedComponent p) →
      ∃a∈connectedComponent p,∃b∈connectedComponent p,∃c∈connectedComponent p,
        s.position a.1=![-r,0,0] ∧ s.position b.1=![0,0,r] ∧ s.position c.1=![0,0,-r]:=by
  intro T p px regular compact
  obtain ⟨circle⟩:=compact_regular_component_is_circle p regular compact
  let E:OrientationCircle≃ₜconnectedComponent p:=orientationCircleHomeomorph.trans circle.symm
  obtain ⟨F,R,fi,ri,ef,er,eg⟩:=every_physical_two_axis_projection_cylinder_carries_the_actual_coordinate_half_turns s horizontal vertical r
  have inject:Injective (fun q:T=>s.position q.1):=s.closedEmbedding.injective.comp Subtype.val_injective
  have opposite:s.position (R p).1=![-r,0,0]:=by rw [er,px];ext i;fin_cases i <;> simp [halfTurnY]
  have fixed:F p=p:=by apply inject;change s.position (F p).1=s.position p.1;rw [ef,px];simp [halfTurnX]
  have free(q:T):R q≠q:=by
    intro eq
    have e:=er q;rw [eq] at e
    have x:=congrFun e 0;have z:=congrFun e 2
    change s.position q.1 0= -s.position q.1 0 at x
    change s.position q.1 2= -s.position q.1 2 at z
    have zero:physicalTwoAxisPlaneProjection s q.1=0:=by
      apply Complex.ext
      · change s.position q.1 0=0;linarith only [x]
      · change s.position q.1 2=0;linarith only [z]
    exact rp.ne' (by rw [←q.property,zero,norm_zero])
  have limits(q:T)(fq:F q=q):q=p ∨ q=R p:=by
    have e:=ef q;rw [fq] at e
    obtain ⟨x,form⟩:=(halfTurnX_fixed_iff _).mp e.symm
    have realP:physicalTwoAxisPlaneProjection s q.1=(x:ℂ):=by
      apply Complex.ext <;> simp [physicalTwoAxisPlaneProjection,←form]
    have absx:|x|=r:=by simpa only [realP,Complex.norm_real,Real.norm_eq_abs] using q.property
    rcases (abs_eq (le_of_lt rp)).mp absx with pos|neg
    · exact Or.inl (inject (form.symm.trans (pos ▸ px.symm)))
    · exact Or.inr (inject (form.symm.trans (neg ▸ opposite.symm)))
  obtain ⟨a,⟨q,qc,w,wc,ne,fq,fw⟩⟩:=a_circular_component_with_axial_reflection_and_free_half_turn_contains_the_other_two_fixed_points p F R fi ri fixed free limits E
  have zpoint(u:T)(fix:F (R u)=u):
      s.position u.1=![0,0,r] ∨ s.position u.1=![0,0,-r]:=by
    have e:=eg u;rw [fix] at e
    have x:=congrFun e 0;have y:=congrFun e 1
    change s.position u.1 0= -s.position u.1 0 at x
    change s.position u.1 1= -s.position u.1 1 at y
    have zero:s.position u.1 0=0:=by linarith only [x]
    have form:s.position u.1=![0,0,s.position u.1 2]:=by
      ext i;fin_cases i
      · exact zero
      · change s.position u.1 1=0;linarith only [y]
      · rfl
    have absz:|s.position u.1 2|=r:=by
      have val:physicalTwoAxisPlaneProjection s u.1=(s.position u.1 2:ℂ)*I:=by
        apply Complex.ext <;> simp [physicalTwoAxisPlaneProjection,zero]
      simpa only [val,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs] using u.property
    rcases (abs_eq rp.le).mp absz with pos|neg
    · left;conv_lhs=>rw [form];rw [pos]
    · right;conv_lhs=>rw [form];rw [neg]
  rcases zpoint q fq with qp|qm
  · rcases zpoint w fw with wp|wm
    · exact (ne (inject (qp.trans wp.symm))).elim
    · exact ⟨R p,a,q,qc,w,wc,opposite,qp,wm⟩
  · rcases zpoint w fw with wp|wm
    · exact ⟨R p,a,w,wc,q,qc,opposite,wp,qm⟩
    · exact (ne (inject (qm.trans wm.symm))).elim
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_actual_compact_regular_cylinder_circle_through_the_positive_horizontal_ray_contains_all_four_axial_points
