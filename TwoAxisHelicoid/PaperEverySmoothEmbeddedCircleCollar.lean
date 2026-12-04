import TwoAxisHelicoid.PaperClosedCurvePositiveNormalJet
import TwoAxisHelicoid.PaperCollarPlaneDifferential
import TwoAxisHelicoid.PaperCompactEmbeddedCurveCollar
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-! An actual annular collar for every smooth embedded regular circle in an
arbitrary Riemann surface. This uses explicit normal thickening and the real
inverse function theorem along the entire compact curve. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology
open scoped Topology ContDiff Manifold

def spinThickQuotient (z : ℂ) : OrientationCircle×ℝ := ((z.re:OrientationCircle),z.im)

theorem spinThickQuotient_local : IsLocalHomeomorph spinThickQuotient := by
  intro z
  obtain ⟨e,m,eq⟩ := (AddCircle.isCoveringMap_coe (1:ℝ)).isLocalHomeomorph z.re
  let j := Complex.equivRealProdCLM.toHomeomorph.toOpenPartialHomeomorph.trans (e.prod (OpenPartialHomeomorph.refl ℝ))
  refine ⟨j,⟨mem_univ _,m,mem_univ _⟩,?_⟩
  funext w
  exact Prod.ext (congrFun eq w.re) rfl

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

omit [T2Space Y] in
theorem spinNormalThickening_locally_invertible {u : RegularSpinCurve Y} {F : SpinThickMap Y} {a : OrientationCircle→ℝ}
    (old : SpinNormalThickening u F a) (pos : ∀ q,0<a q) : IsLocalHomeomorphOn F (univ ×ˢ ({0}:Set ℝ)) := by
  rintro ⟨q,s⟩ ⟨_,hs⟩
  change s=0 at hs
  subst s
  obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective q
  let x := (t:ℂ)
  let y := u.map (t:OrientationCircle)
  let c := chartAt ℂ y
  let Q := spinThickQuotient
  let g := spinThickParameter F
  have gy : g x=y := by simpa [g,x,y,spinThickParameter] using old.center (t:OrientationCircle)
  have d := spin_normal_thickening_has_inv_derivative u old t (pos _)
  obtain ⟨L,dl⟩ := d
  let e := dl.toOpenPartialHomeomorph (c ∘ g)
  have source : x∈e.source := dl.mem_toOpenPartialHomeomorph_source
  have cg : IsLocalHomeomorphOn (c ∘ g) {x} := by
    intro z hz
    rw [Set.mem_singleton_iff.mp hz]
    exact ⟨e,source,rfl⟩
  have ch : IsLocalHomeomorphOn c (g '' {x}) := by
    rintro _ ⟨w,hw,rfl⟩
    have eq : w=x := hw
    subst w
    exact ⟨c,gy ▸ mem_chart_source ℂ _,rfl⟩
  have gg : IsLocalHomeomorphOn g {x} := cg.of_comp_left ch (by rintro z hz;rw [Set.mem_singleton_iff.mp hz];exact (old.smooth t).continuousAt)
  have final := IsLocalHomeomorphOn.of_comp_right (f:=Q) (g:=F) (s:={x}) gg spinThickQuotient_local.isLocalHomeomorphOn
  exact final _ ⟨x,rfl,by simp [Q,x,spinThickQuotient]⟩

theorem smooth_embedded_circle_has_annular_collar (u : RegularSpinCurve Y)
    (su : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter u.map)) (iu : Function.Injective u.map) :
    ∃ (K : SpinAnnularCollar u.map) (F : SpinThickMap Y) (a : OrientationCircle→ℝ) (δ : ℝ),
      SpinNormalThickening u F a ∧ (∀ q,0<a q) ∧ 0<δ ∧ ∀ p,K.chart p=F (p.1,δ*p.2) := by
  obtain ⟨F,a,h,pos⟩ := smooth_regular_circle_has_positive_normal_jet u su
  obtain ⟨K,δ,dd,eq⟩ := embedded_circle_collar_of_local_thickening u.map iu F h.center (spinNormalThickening_locally_invertible h pos)
  exact ⟨K,F,a,δ,h,pos,dd,eq⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.smooth_embedded_circle_has_annular_collar
