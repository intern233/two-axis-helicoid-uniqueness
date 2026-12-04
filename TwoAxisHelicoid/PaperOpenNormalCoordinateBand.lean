import TwoAxisHelicoid.PaperEverySmoothEmbeddedCircleCollar
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-! The jointly C1, nonsingular chart differential of the constructed normal
extension persists on one uniform open band around the full compact circle. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Metric
open scoped Topology ContDiff Manifold
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

def spinCoordinateRegular (f : ℂ→Y) (z : ℂ) : Prop :=
  ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) 1 f z ∧
    ∃ b : Y, f z∈(chartAt ℂ b).source ∧ (fderiv ℝ (chartAt ℂ b ∘ f) z).IsInvertible

theorem spinCoordinateRegular_open (f : ℂ→Y) : IsOpen {z | spinCoordinateRegular f z} := by
  rw [isOpen_iff_mem_nhds]
  rintro z ⟨sm,b,mb,inv⟩
  have cs : ContDiffAt ℝ 1 (chartAt ℂ b ∘ f) z := (((smoothSurfaceChart_at b mb).of_le (by simp)).comp z sm).contDiffAt
  have dc : ContinuousAt (fderiv ℝ (chartAt ℂ b ∘ f)) z := (cs.fderiv_right (m:=0) (by simp)).continuousAt
  let c := chartAt ℂ b
  have near : ∀ᶠ t in 𝓝 z,f t∈c.source := sm.continuousAt (c.open_source.mem_nhds mb)
  filter_upwards [cs.eventually (by simp),near,eventually_eventually_nhds.mpr near,dc.eventually inv.eventually_nhds] with t st mt around it
  refine ⟨?_,b,mt,it⟩
  have eq : f =ᶠ[𝓝 t] c.symm ∘ (c ∘ f) := around.mono (fun q mq=>(c.left_inv mq).symm)
  exact ((((smoothSurfaceChartInverse_at b (c.map_source mt)).of_le (by simp)).comp t st.contMDiffAt) : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) 1 (c.symm ∘ (c ∘ f)) t).congr_of_eventuallyEq eq

theorem spinCoordinateRegular_thick_lift {F : SpinThickMap Y} {z w : ℂ} (eq : spinThickQuotient z=spinThickQuotient w)
    (good : spinCoordinateRegular (spinThickParameter F) z) : spinCoordinateRegular (spinThickParameter F) w := by
  obtain ⟨sm,b,mb,inv⟩ := good
  let B := spinThickParameter F
  let D := z-w
  have shift (s : ℂ) : B (s+D)=B s := by
    apply congrArg F
    change (((s+D).re:OrientationCircle),(s+D).im)=((s.re:OrientationCircle),s.im)
    apply Prod.ext
    · have e := congrArg Prod.fst eq
      change (z.re:OrientationCircle)=(w.re:OrientationCircle) at e
      simp [D,e]
    · have e := congrArg Prod.snd eq
      change z.im=w.im at e
      simp [D,e]
  have ez : w+D=z := by dsimp [D];abel
  have bw : B w=B z := congrArg F eq.symm
  change spinCoordinateRegular B w
  refine ⟨?_,b,bw ▸ mb,?_⟩
  · have ss : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) 1 (B ∘ (fun s : ℂ=>s+D)) w :=
      (ez ▸ sm).comp w (contDiff_id.add contDiff_const).contMDiff.contMDiffAt
    exact ss.congr_of_eventuallyEq (Eventually.of_forall (fun x=>(shift x).symm))
  · let G := chartAt ℂ b ∘ B
    have s : DifferentiableAt ℝ G z := ((((smoothSurfaceChart_at b mb).of_le (by simp)).comp z sm).contDiffAt (n:=1)).differentiableAt (by simp)
    have dr : HasFDerivAt (fun s : ℂ=>s+D) (1:ℂ→L[ℝ]ℂ) w := (hasFDerivAt_id w).add_const D
    have dg := ((ez ▸ s.hasFDerivAt) : HasFDerivAt G (fderiv ℝ G z) (w+D)).comp w dr
    have same : G ∘ (fun s : ℂ=>s+D)=G := funext (fun q=>congrArg (chartAt ℂ b) (shift q))
    rw [same] at dg
    have agree : fderiv ℝ G w=fderiv ℝ G z := by rw [dg.fderiv];rfl
    exact agree ▸ inv

theorem normal_thickening_regular_band (u : RegularSpinCurve Y) {F : SpinThickMap Y} {a : OrientationCircle→ℝ}
    (h : SpinNormalThickening u F a) (pos : ∀ q,0<a q) :
    ∃ ε>0,∀ z : ℂ,|z.im|<ε → spinCoordinateRegular (spinThickParameter F) z := by
  let B := spinThickParameter F
  let R := {z | spinCoordinateRegular B z}
  have op : IsOpen (spinThickQuotient '' R) := spinThickQuotient_local.isOpenMap _ (spinCoordinateRegular_open B)
  have core : univ ×ˢ ({0}:Set ℝ) ⊆ spinThickQuotient '' R := by
    rintro ⟨q,r⟩ ⟨_,m⟩
    change r=0 at m
    subst r
    obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective q
    have e : B (t:ℂ)=u.map (t:OrientationCircle) := by simpa [B,spinThickParameter] using h.center (t:OrientationCircle)
    obtain ⟨L,d⟩ := spin_normal_thickening_has_inv_derivative u h t (pos _)
    refine ⟨(t:ℂ),⟨(h.smooth t).of_le (by simp),u.map (t:OrientationCircle),e ▸ mem_chart_source ℂ _,?_⟩,by simp [spinThickQuotient]⟩
    exact ⟨L,d.hasFDerivAt.fderiv.symm⟩
  obtain ⟨A,J,_,oj,all,inside,safe⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton op core
  obtain ⟨ε,ep,inc⟩ := Metric.mem_nhds_iff.mp (oj.mem_nhds (inside (mem_singleton _)))
  refine ⟨ε,ep,fun z hz=>?_⟩
  have m : spinThickQuotient z∈spinThickQuotient '' R := safe ⟨all (mem_univ _),inc (by simpa [Real.dist_eq,spinThickQuotient] using hz)⟩
  obtain ⟨w,hw,eq⟩ := m
  exact spinCoordinateRegular_thick_lift eq hw

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.normal_thickening_regular_band
