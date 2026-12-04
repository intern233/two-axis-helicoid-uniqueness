import TwoAxisHelicoid.PaperEverySmoothEmbeddedCircleCollar
import TwoAxisHelicoid.PaperEverySurfaceFiniteTransverseCurves
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function
open scoped Topology Manifold ContDiff
variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

/-- A circle in a genuine analytic surface can be moved off any specified point without changing its singular class. -/
theorem spin_embedded_circle_move_off_point (u : RegularSpinCurve Y)
    (sm : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter u.map)) (ij : Injective u.map) (p:Y) :
    ∃ c : C(OrientationCircle,Y), p∉range c ∧ geometricCircleHomologyClass c=geometricCircleHomologyClass u.map := by
  classical
  by_cases hp : p∈range u.map
  · obtain ⟨s,hs⟩:=hp
    obtain ⟨K,_,_,_,_,_,_,_⟩:=smooth_embedded_circle_has_annular_collar u sm ij
    let T : unitInterval × OrientationCircle → OrientationCircle × ℝ:=fun b=>(b.2,(b.1:ℝ))
    have ct : Continuous T := continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst)
    have src (b:unitInterval × OrientationCircle) : T b∈K.chart.source :=
      K.source ⟨mem_univ _,by exact ⟨(by linarith [b.1.property.1]),b.1.property.2⟩⟩
    let H : C(unitInterval × OrientationCircle,Y):=⟨fun b=>K.chart (T b),
      K.chart.continuousOn.comp_continuous ct src⟩
    let c : C(OrientationCircle,Y):=H.comp ⟨fun t=>(1,t),continuous_const.prodMk continuous_id⟩
    refine ⟨c,?_,(geometricCircleHomologyClass_of_free_homotopy (u:=u.map) (v:=c) ⟨{
      toContinuousMap:=H
      map_zero_left:=fun t=>K.center t
      map_one_left:=fun _=>rfl }⟩).symm⟩
    rintro ⟨t,ht⟩
    have val : K.chart (T (1,t))=K.chart (T (0,s)) := ht.trans (hs.symm.trans (K.center s).symm)
    have eq := congrArg Prod.snd (K.chart.injOn (src (1,t)) (src (0,s)) val)
    norm_num [T] at eq
  · exact ⟨u.map,hp,rfl⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_embedded_circle_move_off_point
