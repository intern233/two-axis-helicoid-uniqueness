import TwoAxisHelicoid.PaperEveryLowOriginalMaterialArcContinuesRadiallyToOneContinuousUnboundedSheet
import TwoAxisHelicoid.PaperTheGenuineSignedHeightOnATransverseRadialLiftStaysPositiveFromItsInitialPoint
import TwoAxisHelicoid.PaperStrictlySignedBoundaryDataForceTheEntireTrueExteriorSemicircularSheetToHaveThatStrictSign
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace unitInterval
/-- A strictly signed low semicircle on an arbitrarily prescribed sufficiently
large initial circle gives a sign barrier over the entire physical half plane.
The starting radius threshold is chosen before the material arc. -/
theorem every_strictly_positive_low_material_semicircle_extends_to_a_wholly_positive_exterior_half_plane_wall
    (s:PaperSurface)(N:s.carrier→E3)(nc:Continuous N)(unit:∀q,‖N q‖=1)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    {m:E3}(mu:‖m‖=1)
    (tilt:∀κ>0,∀ε>0,∃R>0,∀p:s.carrier,let y:=coordinateToEuclidean (s.position p)
      R≤‖y‖→κ≤‖‖y‖⁻¹ • y-inner ℝ (‖y‖⁻¹ • y) m • m‖→‖N p-m‖<ε ∨ ‖N p+m‖<ε)
    (P:E3→L[ℝ]ℂ)(piso:∀v,‖fixedNormalProjection m v‖=‖P v‖)
    (β:C(unitInterval,E3))(geom:∀t,‖β t‖=1 ∧ inner ℝ m (β t)=0 ∧ P (β t)=Complex.exp (((Real.pi*(t:ℝ):ℝ):ℂ)*Complex.I))
    (line0:∀r:ℝ,r • β 0∈s.image)(line1:∀r:ℝ,r • β 1∈s.image):
    let X:=coordinateToEuclidean ∘ s.position
    ∃B>0,∀r≥B,∀(b:C(unitInterval,s.carrier))(h:E3→L[ℝ]ℝ), (∀v,|h v|=|inner ℝ m v|)→
      (∀t,fixedNormalProjection m (X (b t))=r • β t ∧ |inner ℝ m (X (b t))|≤r/2 ∧ 0<h (X (b t)))→
      ∃G:C(unitInterval×Ici r,s.carrier),(∀t,G (t,⟨r,show r≤r from le_rfl⟩)=b t) ∧
        ∀t:unitInterval,∀R:Ici r,fixedNormalProjection m (X (G (t,R)))=(R:ℝ) • β t ∧
          |inner ℝ m (X (G (t,R)))|≤(R:ℝ)/2 ∧ inner ℝ m (N (G (t,R)))≠0 ∧ 0<h (X (G (t,R))):=by
  intro X
  obtain ⟨B,bp,lift⟩:=every_low_material_family_on_a_large_circle_extends_to_one_jointly_continuous_outward_sheet
    s N nc unit orth mu tilt (1/4:ℝ) (by norm_num)
  refine ⟨B,bp,?_⟩
  intro r rb b h absH seed
  have rp:0<r:=lt_of_lt_of_le bp rb
  obtain ⟨G,initial,gd⟩:=lift r rb unitInterval β b (fun t=>⟨(geom t).1,by rw [real_inner_comm];exact (geom t).2.1,(seed t).1,(seed t).2.1⟩)
  have base(t:unitInterval):0<h (X (G (t,⟨r,show r≤r from le_rfl⟩))):=by rw [initial];exact (seed t).2.2
  have edge(t:unitInterval)(line:∀a:ℝ,a • β t∈s.image):∀R:Ici r,0<h (X (G (t,R))):=by
    let g:C(Ici r,s.carrier):=G.comp ⟨fun R=>(t,R),continuous_const.prodMk continuous_id⟩
    exact a_positive_initial_signed_height_persists_on_the_entire_projected_transverse_axis_ray
      s N nc unit orth mu (geom t).2.1 line g (fun R=>(gd t R).2.2.2) (fun R=>(gd t R).1) h absH (base t)
  have pm:P m=0:=norm_eq_zero.mp (by rw [←piso,fixedNormalProjection_apply,projectedTangentVelocity];simp [mu])
  have pp(v:E3):P (fixedNormalProjection m v)=P v:=by rw [fixedNormalProjection_apply,projectedTangentVelocity,map_sub,map_smul,pm,smul_zero,sub_zero]
  have data(t:unitInterval)(R:Ici r):P (X (G (t,R)))=(R:ℂ)*Complex.exp (((Real.pi*(t:ℝ):ℝ):ℂ)*Complex.I) ∧
      |inner ℝ m (X (G (t,R)))|≤(R:ℝ) ∧ inner ℝ m (N (G (t,R)))≠0:=by
    refine ⟨?_,le_trans (gd t R).2.2.1 (by have := rp.le.trans (show r≤(R:ℝ) from R.2);linarith),(gd t R).2.2.2⟩
    rw [←pp (X (G (t,R))),show fixedNormalProjection m (X (G (t,R)))=(R:ℝ) • β t from (gd t R).1,map_smul,(geom t).2.2]
    rfl
  obtain ⟨p,px⟩:=line0 0
  have xp:X p=0:=by simpa only [zero_smul] using px
  have varies:∃p q:s.carrier,h (X p)≠h (X q):=⟨b 0,p,by rw [xp,h.map_zero];exact (seed 0).2.2.ne'⟩
  have pos:=strictly_positive_height_on_the_three_actual_edges_forces_positive_height_on_the_entire_exterior_semicircular_sheet
    s N nc unit orth mu tilt P piso h absH rp G data (fun R=>⟨edge 0 line0 R,edge 1 line1 R⟩) base varies
  exact ⟨G,initial,fun t R=>⟨(gd t R).1,(gd t R).2.2.1,(gd t R).2.2.2,pos t R⟩⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_strictly_positive_low_material_semicircle_extends_to_a_wholly_positive_exterior_half_plane_wall
