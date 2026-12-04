import TwoAxisHelicoid.PaperActualShiftedIntersectionCount
import TwoAxisHelicoid.PaperRadialInverseAtParallel
import TwoAxisHelicoid.PaperRegularLevelForCurveProjection
import TwoAxisHelicoid.PaperEmbeddedCurveIntersectionDual

/-! Reciprocity of the genuine intersection characters of two embedded
curves, including arbitrary tangencies and common arcs. A Sard regular
parallel of one curve computes both character evaluations simultaneously. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology CategoryTheory
open scoped Topology ContDiff Manifold
variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

theorem embedded_pair_has_common_regular_parallel (v : RegularSpinCurve Y) (sv : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) 1 (circleRealParameter v.map))
    (iv : Function.Injective v.map) (u : RegularSpinCurve Y)
    (K : SpinAnnularCollar u.map) (F : SpinThickMap Y) {a : OrientationCircle→ℝ} {δ : ℝ}
    (h : SpinNormalThickening u F a) (positive : ∀ q,0<a q) (dp : 0<δ) (equation : ∀ p,K.chart p=F (p.1,δ*p.2)) :
    ∃ w : C(OrientationCircle,Y),
      ContinuousMap.Homotopic u.map w ∧ ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) 1 (circleRealParameter w) ∧
      Function.Injective w ∧ spinCurvesMutuallyTransverse w v.map ∧
      ((range w ∩ range v.map).ncard:ZMod 2)=K.singularIntersection (geometricCircleHomologyClass v.map) := by
  obtain ⟨ε,ep,band⟩ := normal_thickening_regular_band u h positive
  let H := fun t : ℝ=>(K.chart.symm (v.map (t:OrientationCircle))).2
  let radius := min 1 (ε/δ)
  have rp : 0<radius := lt_min one_pos (div_pos ep dp)
  obtain ⟨s,sm,safe⟩ := finite_curves_have_arbitrarily_small_regular_level (I:=Unit) (fun _=>H) radius rp
  have s1 : s<1 := sm.2.trans_le (min_le_left ..)
  have sint : s∈Ioo (-1:ℝ) 1 := ⟨by linarith [sm.1],s1⟩
  have sc : s∈Icc (-1:ℝ) 1 := ⟨sint.1.le,sint.2.le⟩
  let w := K.parallel s sc
  have sg (r : ℝ) : spinCoordinateRegular (spinThickParameter F) ((r:ℂ)+((δ*s:ℝ):ℂ)*I) := by
    apply band
    simpa [abs_of_pos (mul_pos dp sm.1),mul_comm] using (lt_div_iff₀ dp).mp (sm.2.trans_le (min_le_right ..))
  have atHit (r t : ℝ) (hit : w (r:OrientationCircle)=v.map (t:OrientationCircle)) :
      let c := chartAt ℂ (w (r:OrientationCircle))
      HasDerivAt H (deriv H t) t ∧ deriv H t≠0 ∧
      crossingDeterminant (deriv (c ∘ circleRealParameter w) r) (deriv (c ∘ circleRealParameter v.map) t)≠0 := by
    intro c
    obtain ⟨dd,iff⟩ := collar_radial_derivative_at_parallel K F dp equation s sc v.map sv r t hit (sg r)
    have m : ((r:OrientationCircle),s)∈K.chart.source := K.source ⟨mem_univ _,sc⟩
    have eq : H t=s := by
      change (K.chart.symm (v.map (t:OrientationCircle))).2=s
      rw [←hit]
      exact congrArg Prod.snd (K.chart.left_inv m)
    have nz := safe () t dd eq
    exact ⟨dd.hasDerivAt,nz,iff.mp nz⟩
  refine ⟨w,K.parallel_homotopic s sc,K.parallel_C1 s sc F equation sg,K.parallel_injective s sc,
    fun r t hit=>(atHit r t hit).2.2,?_⟩
  apply (K.regular_parallel_intersection v.map iv s sint ?_).2
  intro t m
  obtain ⟨q,eq⟩ := m
  obtain ⟨r,rfl⟩ := QuotientAddGroup.mk_surjective q
  exact ⟨deriv H t,(atHit r t eq).2.1,(atHit r t eq).1⟩

def smoothEmbeddedCurveDual (u : RegularSpinCurve Y)
    (su : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter u.map)) (iu : Function.Injective u.map) :
    geometricSingularH1 Y ⟶ spinCoefficient :=
  (smooth_embedded_circle_has_annular_collar u su iu).choose.singularIntersection

theorem smoothEmbeddedCurveDual_eval (u : RegularSpinCurve Y)
    (su : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter u.map)) (iu : Function.Injective u.map)
    (v : C(OrientationCircle,Y)) (sv : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) 1 (circleRealParameter v))
    (iv : Function.Injective v) (tr : spinCurvesMutuallyTransverse u.map v) :
    ((range u.map ∩ range v).ncard:ZMod 2)=smoothEmbeddedCurveDual u su iu (geometricCircleHomologyClass v) := by
  let K := (smooth_embedded_circle_has_annular_collar u su iu).choose
  obtain ⟨F,a,δ,h,pos,dp,eq⟩ := (smooth_embedded_circle_has_annular_collar u su iu).choose_spec
  exact (K.geometric_intersections_evaluate v iv (h.collar_transverse pos K dp eq v sv tr)).2

theorem smooth_embedded_intersection_characters_symmetric (u v : RegularSpinCurve Y)
    (su : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter u.map)) (sv : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter v.map))
    (iu : Function.Injective u.map) (iv : Function.Injective v.map) :
    smoothEmbeddedCurveDual u su iu (geometricCircleHomologyClass v.map)=smoothEmbeddedCurveDual v sv iv (geometricCircleHomologyClass u.map) := by
  let K := (smooth_embedded_circle_has_annular_collar u su iu).choose
  obtain ⟨F,a,δ,h,pos,dp,eq⟩ := (smooth_embedded_circle_has_annular_collar u su iu).choose_spec
  obtain ⟨w,hom,sw,iw,tr,count⟩ := embedded_pair_has_common_regular_parallel v v.smooth iv u K F h pos dp eq
  have cmp := smoothEmbeddedCurveDual_eval v sv iv w sw iw tr.swap
  rw [inter_comm,←geometricCircleHomologyClass_of_free_homotopy hom] at cmp
  exact count.symm.trans cmp

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.smooth_embedded_intersection_characters_symmetric
