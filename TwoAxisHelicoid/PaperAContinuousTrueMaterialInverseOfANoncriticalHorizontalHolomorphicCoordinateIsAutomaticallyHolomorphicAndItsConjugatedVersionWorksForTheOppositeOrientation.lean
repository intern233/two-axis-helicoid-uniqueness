import TwoAxisHelicoid.PaperHeightPoleOfExteriorImage
import Mathlib.Analysis.Calculus.Deriv.Star
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace
open scoped Topology RealInnerProductSpace
/-- The actual continuous matched material branch is holomorphic in a true noncritical horizontal coordinate. No holomorphic inverse is supplied as an extra hypothesis. -/
theorem a_continuous_material_branch_lifting_an_actual_holomorphic_horizontal_coordinate_is_holomorphic_at_each_noncritical_seed
    (W G E F:ℂ→ℂ){z:ℂ}(aw:AnalyticAt ℂ W (G z))(nz:deriv W (G z)≠0)(c:ContinuousAt G z)(e:AnalyticAt ℂ E z)
    (germ:(W∘G)=ᶠ[𝓝 z] E)(af:AnalyticAt ℂ F (G z)):
    AnalyticAt ℂ G z ∧ AnalyticAt ℂ (F∘G) z:=by
  let S:=aw.hasStrictDerivAt.localInverse _ _ _ nz
  have center:W (G z)=E z:=germ.self_of_nhds
  have hs:AnalyticAt ℂ S (E z):=center▸aw.analyticAt_localInverse nz
  have gp:G=ᶠ[𝓝 z] S∘E:=by
    filter_upwards [c.eventually (aw.hasStrictDerivAt.eventually_left_inverse nz),germ] with u left eq
    change G u=S (E u)
    exact left.symm.trans (congrArg S eq)
  have ag:AnalyticAt ℂ G z:=(hs.comp e).congr gp.symm
  exact ⟨ag,af.comp ag⟩
/-- Conjugating both variable and value of a holomorphic germ leaves it holomorphic. -/
theorem conjugation_of_the_argument_and_of_the_value_of_one_holomorphic_germ_is_analytic
    (F:ℂ→ℂ){z:ℂ}(af:AnalyticAt ℂ F (starRingEnd ℂ z)):
    AnalyticAt ℂ (fun w=>starRingEnd ℂ (F (starRingEnd ℂ w))) z:=by
  obtain ⟨r,rp,all⟩:=Metric.eventually_nhds_iff_ball.mp af.eventually_analyticAt
  have h:DifferentiableOn ℂ (fun w=>starRingEnd ℂ (F (starRingEnd ℂ w))) (ball z r):=by
    intro w hw
    have hc:starRingEnd ℂ w∈ball (starRingEnd ℂ z) r:=by simpa [mem_ball,dist_eq_norm,←map_sub] using hw
    simpa only [Function.comp_def,Complex.conj_conj] using (all _ hc).differentiableAt.conj_conj.differentiableWithinAt
  exact (h.analyticOnNhd isOpen_ball) _ (mem_ball_self rp)
/-- For the reversed spatial orientation the genuine conjugated height, whose imaginary part changes sign, is holomorphic after matching physical horizontal coordinates. -/
theorem the_conjugate_of_the_true_height_of_a_continuous_material_branch_is_holomorphic_when_the_global_horizontal_coordinate_has_reversed_orientation
    (W G E F:ℂ→ℂ){z:ℂ}(aw:AnalyticAt ℂ W (G z))(nz:deriv W (G z)≠0)(c:ContinuousAt G z)(e:AnalyticAt ℂ E z)
    (germ:(fun w=>starRingEnd ℂ (W (G w)))=ᶠ[𝓝 z] E)(af:AnalyticAt ℂ F (G z)):
    AnalyticAt ℂ (fun w=>starRingEnd ℂ (F (G w))) z:=by
  let C:=starRingEnd ℂ
  let V:=G∘C
  let L(w:ℂ):=C (E (C w))
  have iv:C (C z)=z:=Complex.conj_conj _
  have vz:V (C z)=G z:=by change G (C (C z))=G z;rw [iv]
  have vc:ContinuousAt V (C z):=by
    apply ContinuousAt.comp_of_eq _ Complex.continuous_conj.continuousAt iv
    exact c
  have el:AnalyticAt ℂ L (C z):=conjugation_of_the_argument_and_of_the_value_of_one_holomorphic_germ_is_analytic E (by change AnalyticAt ℂ E (C (C z));rw [iv];exact e)
  have cg:(W∘V)=ᶠ[𝓝 (C z)] L:=by
    have t:Tendsto C (𝓝 (C z)) (𝓝 z):=by have tt:Tendsto C (𝓝 (C z)) (𝓝 (C (C z))):=Complex.continuous_conj.continuousAt.tendsto; rwa [iv] at tt
    filter_upwards [germ.comp_tendsto t] with w hw
    change W (G (C w))=C (E (C w))
    have vv:=congrArg C hw
    exact (Complex.conj_conj _).symm.trans vv
  have zz:=a_continuous_material_branch_lifting_an_actual_holomorphic_horizontal_coordinate_is_holomorphic_at_each_noncritical_seed W V L F (z:=C z) (vz.symm▸aw) (by rwa [vz]) vc el cg (vz.symm▸af)
  have lift:=conjugation_of_the_argument_and_of_the_value_of_one_holomorphic_germ_is_analytic (F∘V) (z:=z) zz.2
  simpa only [V,Function.comp_def,Complex.conj_conj,C] using lift
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_continuous_material_branch_lifting_an_actual_holomorphic_horizontal_coordinate_is_holomorphic_at_each_noncritical_seed
#print axioms TwoAxisHelicoid.Paper.the_conjugate_of_the_true_height_of_a_continuous_material_branch_is_holomorphic_when_the_global_horizontal_coordinate_has_reversed_orientation
