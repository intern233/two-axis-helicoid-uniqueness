import TwoAxisHelicoid.PaperMovingRegularFiber
import TwoAxisHelicoid.PaperGeometricTransversalityInCollar

/-! The same homology character cut out by a central embedded curve counts
intersections with each regular parallel in its geometric collar. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology CategoryTheory
open scoped Topology
variable {Y : Type} [TopologicalSpace Y] [T2Space Y]
variable {u : C(OrientationCircle,Y)} (K : SpinAnnularCollar u)

theorem SpinAnnularCollar.local_parallel_cut (s : ℝ) (hs : s∈Ioo (-1:ℝ) 1) (t : OrientationCircle) :
    ∀ᶠ y in 𝓝 (K.parallel s ⟨hs.1.le,hs.2.le⟩ t),K.cut y=(((K.chart.symm y).2/2:ℝ):OrientationCircle) := by
  have m : (t,s)∈K.chart.source := K.source ⟨mem_univ _,⟨hs.1.le,hs.2.le⟩⟩
  have yt := K.chart.map_source m
  have base : (K.chart.symm (K.chart (t,s))).2=s := congrArg Prod.snd (K.chart.left_inv m)
  have cont : ContinuousAt (fun y=>(K.chart.symm y).2) (K.chart (t,s)) := continuous_snd.continuousAt.comp (K.chart.symm.continuousAt yt)
  have near : (K.chart.symm (K.chart (t,s))).2∈Ioo (-1:ℝ) 1 := by rw [base];exact hs
  change ∀ᶠ y in 𝓝 (K.chart (t,s)),_
  filter_upwards [K.chart.open_target.mem_nhds yt,cont (isOpen_Ioo.mem_nhds near)] with y hy normal
  change K.cutFun y=_
  rw [SpinAnnularCollar.cutFun,ite_eq_left hy]
  simp only [spinCollarCutCoordinate,min_eq_right normal.2.le,max_eq_right normal.1.le]

theorem SpinAnnularCollar.regular_parallel_intersection (v : C(OrientationCircle,Y)) (iv : Function.Injective v)
    (s : ℝ) (hs : s∈Ioo (-1:ℝ) 1)
    (test : ∀ t : ℝ,v (t:OrientationCircle)∈range (K.parallel s ⟨hs.1.le,hs.2.le⟩) →
      ∃ d : ℝ,d≠0 ∧ HasDerivAt (fun x : ℝ=>(K.chart.symm (v (x:OrientationCircle))).2) d t) :
    let w := K.parallel s ⟨hs.1.le,hs.2.le⟩
    (range w ∩ range v).Finite ∧ ((range w ∩ range v).ncard:ZMod 2)=K.singularIntersection (geometricCircleHomologyClass v) := by
  intro w
  let U := spinShiftCircleMap (K.cut.comp v) (s/2)
  let T := U ⁻¹' ({0}:Set OrientationCircle)
  have fiber (t : OrientationCircle) : t∈T ↔ v t∈range w := by
    change v t∈(spinShiftCircleMap K.cut (s/2)) ⁻¹' {0} ↔ _
    rw [K.shifted_cut_fiber s hs]
  have reg : spinCircleZeroRegular U := by
    intro x hx
    have pt := (fiber (x:OrientationCircle)).mp hx
    obtain ⟨d,nz,dh⟩ := test x pt
    obtain ⟨r,e⟩ := pt
    have proj := K.local_parallel_cut s hs r
    change w r=v (x:OrientationCircle) at e
    change ∀ᶠ y in 𝓝 (w r),_ at proj
    rw [e] at proj
    refine ⟨fun t=>(K.chart.symm (v (t:OrientationCircle))).2/2-s/2,d/2,div_ne_zero nz (by norm_num),(dh.div_const 2).sub_const (s/2),?_⟩
    have cv := (v.continuous.comp (QuotientAddGroup.continuous_mk : Continuous (fun t : ℝ=>(t:OrientationCircle)))).continuousAt (x:=x)
    filter_upwards [cv.eventually proj] with t ht
    change (((K.chart.symm (v (t:OrientationCircle))).2/2-s/2:ℝ):OrientationCircle)=K.cut (v (t:OrientationCircle))-((s/2:ℝ):OrientationCircle)
    rw [AddCircle.coe_sub]
    exact congrArg (fun z : OrientationCircle=>z-((s/2:ℝ):OrientationCircle)) ht.symm
  have bij : BijOn v T (range w ∩ range v) := by
    refine ⟨fun t ht=>⟨(fiber t).mp ht,mem_range_self _⟩,iv.injOn,?_⟩
    rintro _ ⟨h,⟨t,rfl⟩⟩
    exact ⟨t,(fiber t).mpr h,rfl⟩
  refine ⟨bij.finite_iff_finite.mp reg.finite,?_⟩
  rw [←bij.ncard_eq]
  calc
    (T.ncard:ZMod 2) = _ := regular_fiber_count_is_singular_character U reg
    _ = _ := shifted_circle_degree_character (K.cut.comp v) (s/2)
    _ = _ := congrArg (fun z=>spinOrientationDegreeCharacter z) (geometricCircleHomologyClass_map K.cut v).symm

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinAnnularCollar.regular_parallel_intersection
