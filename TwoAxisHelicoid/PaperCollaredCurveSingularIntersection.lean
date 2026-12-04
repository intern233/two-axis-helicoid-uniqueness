import TwoAxisHelicoid.PaperAnnularCollarIntersectionCut
import TwoAxisHelicoid.PaperRegularFiberSingularIntersection

/-! The geometric intersection with a collared embedded curve is the evaluation
of a linear character on actual singular H1. The count is over image points. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology CategoryTheory
open scoped Topology
variable {Y : Type} [TopologicalSpace Y] [T2Space Y]
variable {u : C(OrientationCircle,Y)} (K : SpinAnnularCollar u)

omit [T2Space Y] in
def SpinAnnularCollar.transverseCircle (v : C(OrientationCircle,Y)) : Prop :=
  ∀ x : ℝ,v (x:OrientationCircle)∈range u → ∃ d : ℝ,d≠0 ∧
    HasDerivAt (fun t : ℝ=>(K.chart.symm (v (t:OrientationCircle))).2) d x

theorem SpinAnnularCollar.local_cut {t : OrientationCircle} :
    ∀ᶠ y in 𝓝 (u t),K.cut y=(((K.chart.symm y).2/2:ℝ):OrientationCircle) := by
  have m : (t,(0:ℝ))∈K.chart.source := K.source ⟨mem_univ _,by norm_num⟩
  have yt : u t∈K.chart.target := K.center t ▸ K.chart.map_source m
  have base : (K.chart.symm (u t)).2=0 := by rw [←K.center,K.chart.left_inv m]
  have cont : ContinuousAt (fun y=>(K.chart.symm y).2) (u t) := continuous_snd.continuousAt.comp (K.chart.symm.continuousAt yt)
  have mid : (K.chart.symm (u t)).2∈Ioo (-1:ℝ) 1 := by rw [base];norm_num
  filter_upwards [K.chart.open_target.mem_nhds yt,cont (isOpen_Ioo.mem_nhds mid)] with y hy real
  change K.cutFun y=_
  rw [SpinAnnularCollar.cutFun,ite_eq_left hy]
  simp only [spinCollarCutCoordinate,min_eq_right real.2.le,max_eq_right real.1.le]

theorem SpinAnnularCollar.comp_zero_regular (v : C(OrientationCircle,Y)) (tr : K.transverseCircle v) :
    spinCircleZeroRegular (K.cut.comp v) := by
  intro x hx
  have yz : v (x:OrientationCircle)∈(K.cut ⁻¹' {0}) := hx
  rw [K.cut_zero_fiber] at yz
  obtain ⟨d,nz,hd⟩ := tr x yz
  obtain ⟨t,e⟩ := yz
  have cont : ContinuousAt (fun s : ℝ=>v (s:OrientationCircle)) x := (v.continuous.comp continuous_quotient_mk').continuousAt
  refine ⟨fun s=>(K.chart.symm (v (s:OrientationCircle))).2/2,d/2,div_ne_zero nz (by norm_num),hd.div_const 2,?_⟩
  have loc := K.local_cut (t:=t)
  rw [e] at loc
  exact (cont.eventually loc).mono (fun _ eq=>eq.symm)

def SpinAnnularCollar.singularIntersection : geometricSingularH1 Y ⟶ spinCoefficient :=
  geometricSingularH1Map K.cut ≫ spinOrientationDegreeCharacter

theorem SpinAnnularCollar.geometric_intersections_evaluate (v : C(OrientationCircle,Y))
    (iv : Function.Injective v) (tr : K.transverseCircle v) :
    (range u ∩ range v).Finite ∧ ((range u ∩ range v).ncard:ZMod 2)=K.singularIntersection (geometricCircleHomologyClass v) := by
  have reg := K.comp_zero_regular v tr
  let S := (K.cut.comp v) ⁻¹' ({0}:Set OrientationCircle)
  have ez (t : OrientationCircle) : t∈S ↔ v t∈range u := by
    change v t∈K.cut ⁻¹' {0} ↔ _
    rw [K.cut_zero_fiber]
  have bij : BijOn v S (range u ∩ range v) := by
    refine ⟨fun t ht=>⟨(ez t).mp ht,mem_range_self _⟩,iv.injOn,?_⟩
    rintro _ ⟨hu,⟨t,rfl⟩⟩
    exact ⟨t,(ez t).mpr hu,rfl⟩
  refine ⟨bij.finite_iff_finite.mp reg.finite,?_⟩
  rw [←bij.ncard_eq]
  exact regular_pullback_fiber_count_is_singular_character K.cut v reg

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinAnnularCollar.geometric_intersections_evaluate
