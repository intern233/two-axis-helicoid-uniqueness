import TwoAxisHelicoid.PaperAxisCompactification
import TwoAxisHelicoid.PaperVerticalAxisEssential
import TwoAxisHelicoid.CompactifiedAxisPeriod
import TwoAxisHelicoid.TorusContinuousPeriodAction

/-! The two actual axis circles have independent nonzero topological
lattice periods. Actual Schwarz reflection fixes one period and negates
the other. No conformal filling or helicoidal end is used. -/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology Function

theorem paper_two_axes_independent_topological_periods (s : PaperSurface)
    (horizontal : ∀ t : ℝ, (![t,0,0] : Fin 3 → ℝ)∈range s.position)
    (vertical : ∀ t : ℝ, (![0,0,t] : Fin 3 → ℝ)∈range s.position) :
    ∃ (γX γZ : ℝ → s.carrier) (ξX ξZ : ℝ → ℂ) (v w : ℂ),
      IsClosedEmbedding γX ∧ IsClosedEmbedding γZ ∧
      (∀ t, s.position (γX t)=![t,0,0]) ∧
      (∀ t, s.position (γZ t)=![0,0,t]) ∧
      IsClosedEmbedding ξX ∧ IsClosedEmbedding ξZ ∧
      (∀ t, periodTorusProjection s.modelTorus (ξX t)=
        s.topologicalCompactification (OnePoint.map γX
          (onePointRealOrientationCircle.symm (t : OrientationCircle)))) ∧
      (∀ t, periodTorusProjection s.modelTorus (ξZ t)=
        s.topologicalCompactification (OnePoint.map γZ
          (onePointRealOrientationCircle.symm (t : OrientationCircle)))) ∧
      v∈s.modelTorus.lattice ∧ w∈s.modelTorus.lattice ∧
      (∀ t, ξX (t+1)=ξX t+v) ∧ (∀ t, ξZ (t+1)=ξZ t+w) ∧
      LinearIndependent ℝ ![v,w] := by
  let : LocallyCompactSpace s.carrier := ChartedSpace.locallyCompactSpace ℂ _
  obtain ⟨o,γX,γZ,f,g,_,closedX,closedZ,lineX,lineZ,_,_,_,_,_,_,_,reverseZ,_,fixedX,_,_⟩ :=
    paper_coordinate_axes_compactification s horizontal vertical
  obtain ⟨δX,_,actualX,_,essentialX⟩ := paper_axis_essential_compactification s horizontal
  obtain ⟨δZ,_,actualZ,essentialZ⟩ := paper_vertical_axis_essential_compactification s vertical
  have eqX : δX=γX := funext (fun t => s.closedEmbedding.injective
    ((actualX t).trans (lineX t).symm))
  have eqZ : δZ=γZ := funext (fun t => s.closedEmbedding.injective
    ((actualZ t).trans (lineZ t).symm))
  rw [eqX] at essentialX
  rw [eqZ] at essentialZ
  let T := s.topologicalCompactification
  let H := onePointRealOrientationCircle
  obtain ⟨uX,ξX,coordinateX,properX,projectionX,v,memberV,nonzeroV,periodX⟩ :=
    compactified_essential_line_orientation_period s.modelTorus T γX closedX essentialX
  obtain ⟨uZ,ξZ,coordinateZ,properZ,projectionZ,w,memberW,nonzeroW,periodZ⟩ :=
    compactified_essential_line_orientation_period s.modelTorus T γZ closedZ essentialZ
  let F := T.symm.trans (f.onePointCongr.trans T)
  have ownAxis (p : OnePoint ℝ) :
      f.onePointCongr (OnePoint.map γX p)=OnePoint.map γX p := by
    have member : OnePoint.map γX p∈{q | f.onePointCongr q=q} :=
      fixedX.symm ▸ mem_range_self p
    exact member
  have otherAxis (p : OnePoint ℝ) :
      f.onePointCongr (OnePoint.map γZ p)=
        OnePoint.map γZ ((Homeomorph.neg ℝ).onePointCongr p) := by
    induction p using OnePoint.rec with
    | infty => rfl
    | coe p => exact congrArg (OnePoint.some : s.carrier → OnePoint s.carrier) (reverseZ p)
  have own (q : OrientationCircle) : F (uX q)=uX (id q) := by
    rw [coordinateX]
    change T (f.onePointCongr (T.symm (T (OnePoint.map γX (H.symm q)))) )=uX q
    rw [T.symm_apply_apply,ownAxis,coordinateX]
  let k := H.symm.trans ((Homeomorph.neg ℝ).onePointCongr.trans H)
  have other (q : OrientationCircle) : F (uZ q)=uZ (k q) := by
    rw [coordinateZ,coordinateZ]
    change T (f.onePointCongr (T.symm (T (OnePoint.map γZ (H.symm q)))))=
      T (OnePoint.map γZ (H.symm (H ((Homeomorph.neg ℝ).onePointCongr (H.symm q)))))
    rw [T.symm_apply_apply,H.symm_apply_apply,otherAxis]
  obtain ⟨z,hz⟩ := (Quotient.mk_surjective : Surjective (periodTorusProjection s.modelTorus))
    (F (periodTorusProjection s.modelTorus 0))
  obtain ⟨G,continuousG,_,liftG⟩ := torus_continuous_map_has_lift s.modelTorus s.modelTorus
    F.continuous 0 z hz
  obtain ⟨A,action⟩ := continuous_torus_lift_has_linear_period_action s.modelTorus s.modelTorus
    F G continuousG liftG
  have positive : A v=v := by
    have eigen := torus_circle_equivariance_period_eigenvector s.modelTorus F G continuousG liftG
      A action uX ξX properX.continuous projectionX v memberV periodX id 1
      orientationCircle_degree_id own
    simpa only [Int.cast_one,one_smul] using eigen
  have negative : A w= -w := by
    have eigen := torus_circle_equivariance_period_eigenvector s.modelTorus F G continuousG liftG
      A action uZ ξZ properZ.continuous projectionZ w memberW periodZ k (-1)
      onePoint_real_negation_circle_degree other
    simpa only [Int.cast_neg,Int.cast_one,neg_one_smul] using eigen
  exact ⟨γX,γZ,ξX,ξZ,v,w,closedX,closedZ,lineX,lineZ,properX,properZ,
    fun t => (projectionX t).trans (coordinateX _),
    fun t => (projectionZ t).trans (coordinateZ _),memberV,memberW,periodX,periodZ,
    nonzero_opposite_eigenvectors_independent A v w nonzeroV nonzeroW positive negative⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_two_axes_independent_topological_periods
