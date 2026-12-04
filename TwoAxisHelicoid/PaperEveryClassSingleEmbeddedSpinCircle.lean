import TwoAxisHelicoid.PaperSingleCurveMarkedCrossing
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Function CategoryTheory
open scoped Topology ContDiff Manifold
variable {Y:Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

theorem single_curve_unmarked_crossing_erase (u:RegularSpinCurve Y)
    (good:GoodOrdinarySpinFamily (spinSingletonFamily u)) (a b:OrientationCircle)
    (ne:a≠b) (same:u.map a=u.map b) :
    ∃ w:RegularSpinCurve Y,GoodOrdinarySpinFamily (spinSingletonFamily w) ∧
      geometricCircleHomologyClass w.map=geometricCircleHomologyClass u.map ∧
      (spinCurveMultipleImage w.map).ncard+1=(spinCurveMultipleImage u.map).ncard :=by
  obtain ⟨r,rfl⟩:=QuotientAddGroup.mk_surjective a
  obtain ⟨s,hs,mark⟩:=positive_time_between_circle_parameters ne
  let hu:=good.smooth ()
  let v:=spinRotatedRegular u hu r
  have par:SpinFiberParam (⇑v.map) (⇑u.map):=⟨Equiv.addRight (r:OrientationCircle),fun _=>rfl⟩
  have sv:ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter v.map):=spinRotatedMap_smooth hu r
  have gv:GoodOrdinarySpinFamily (spinSingletonFamily v):=good.transport (fun _=>sv)
    ((spinSingletonFamily_params v).trans (par.trans (spinSingletonFamily_params u).symm))
  have cross:circleRealParameter v.map 0=circleRealParameter v.map s:=by
    change u.map (((0:ℝ):OrientationCircle)+(r:OrientationCircle))=u.map ((s:OrientationCircle)+(r:OrientationCircle))
    rw [AddCircle.coe_zero,zero_add,mark]
    exact same
  obtain ⟨w,gw,cl,count⟩:=single_curve_marked_crossing_erase v gv s hs cross
  have tan:=congrArg (geometricSingularH1Map (nonzeroTangentProjection (Y:=Y))) (spinRotatedRegular_tangentClass u hu r)
  have cls:geometricCircleHomologyClass v.map=geometricCircleHomologyClass u.map:=by
    simpa only [RegularSpinCurve.tangentClass,regularCurveTangentH1_projection] using tan
  exact ⟨w,gw,cl.trans cls,count.trans (congrArg Set.ncard par.multipleImage)⟩

/-- Every prescribed mod-two singular homology class, including zero, has
one smooth, regular, embedded circle representative on the given surface. -/
theorem every_class_has_one_smooth_embedded_circle [ConnectedSpace Y] (x:geometricSingularH1 Y) :
    ∃ u:SpinEmbeddedCircle Y,u.homology=x :=by
  classical
  let : LocallyPathConnectedSpace Y:=ChartedSpace.locallyPathConnectedSpace ℂ Y
  let : PathConnectedSpace Y:=PathConnectedSpace.of_locallyPathConnectedSpace
  let P:=fun n:ℕ=>∃ u:RegularSpinCurve Y,GoodOrdinarySpinFamily (spinSingletonFamily u) ∧
    geometricCircleHomologyClass u.map=x ∧ (spinCurveMultipleImage u.map).ncard=n
  obtain ⟨v,sv,cls,tr,fin,fib⟩:=surfaceSingularH1_ordinary_double_point_representative x
  have ex:∃n,P n:=⟨_,v,spinSingletonFamily_good v sv tr fin fib,cls,rfl⟩
  obtain ⟨u,good,cl,count⟩:=Nat.find_spec ex
  have inj:Injective u.map:=by
    intro a b same
    by_contra neq
    obtain ⟨w,gw,eq,removed⟩:=single_curve_unmarked_crossing_erase u good a b neq same
    have le:=Nat.find_min' ex (show P (spinCurveMultipleImage w.map).ncard from ⟨w,gw,eq.trans cl,rfl⟩)
    omega
  exact ⟨⟨u,good.smooth (),inj⟩,cl⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.single_curve_unmarked_crossing_erase
#print axioms TwoAxisHelicoid.Paper.every_class_has_one_smooth_embedded_circle
