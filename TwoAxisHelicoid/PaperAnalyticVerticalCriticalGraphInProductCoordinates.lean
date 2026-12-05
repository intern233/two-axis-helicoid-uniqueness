import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Analytic.IsolatedZeros
import TwoAxisHelicoid.RegularCutHalfPlaneCharts
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology

/-- A real analytic level with nonzero transverse derivative is a single
real analytic graph in the specified product coordinates. -/
theorem analytic_planar_level_is_an_analytic_vertical_graph {g:ℝ×ℝ→ℝ}{p:ℝ×ℝ}
    (an:AnalyticAt ℝ g p)(trans:fderiv ℝ g p (0,1)≠0):
    ∃φ:ℝ→ℝ,AnalyticAt ℝ φ p.1 ∧ φ p.1=p.2 ∧
      (∀ᶠ w in 𝓝 p,g w=g p↔w.2=φ w.1) ∧ (∀ᶠ t in 𝓝 p.1,g (t,φ t)=g p):=by
  let A:=fderiv ℝ g p
  let D:=(ContinuousLinearMap.fst ℝ ℝ ℝ).prod A
  have inj:Injective D:=by
    apply (injective_iff_map_eq_zero _).mpr
    intro v at0
    have vx:v.1=0:=congrArg Prod.fst at0
    have vy:A v=0:=congrArg Prod.snd at0
    have vec:v=v.2 • ((0,1):ℝ×ℝ):=by ext <;> simp [vx]
    have t:v.2*A (0,1)=0:=calc
      _=A (v.2 • ((0,1):ℝ×ℝ)):=(map_smul A _ _).symm
      _=A v:=congrArg A vec.symm
      _=0:=vy
    exact Prod.ext vx ((mul_eq_zero.mp t).resolve_right trans)
  let E: (ℝ×ℝ) ≃L[ℝ] (ℝ×ℝ):=(LinearEquiv.ofBijective D.toLinearMap ⟨inj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl (f:=D.toLinearMap)).mp inj⟩).toContinuousLinearEquiv
  let f:=fun w:ℝ×ℝ=>(w.1,g w)
  have af:AnalyticAt ℝ f p:=((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt p).prod an
  have df:HasStrictFDerivAt f E.toContinuousLinearMap p:=(ContinuousLinearMap.fst ℝ ℝ ℝ).hasStrictFDerivAt.prodMk an.hasStrictFDerivAt
  let e:=df.toOpenPartialHomeomorph f
  have ps:p∈e.source:=df.mem_toOpenPartialHomeomorph_source
  have inv:AnalyticAt ℝ e.symm (f p):=by
    obtain ⟨P,series⟩:=af
    apply (e.hasFPowerSeriesAt_symm ps series (i:=E) ?_).analyticAt
    apply (continuousMultilinearCurryFin1 ℝ (ℝ×ℝ) (ℝ×ℝ)).injective
    exact (series.hasFDerivAt.unique df.hasFDerivAt).trans ((continuousMultilinearCurryFin1 ℝ (ℝ×ℝ) (ℝ×ℝ)).apply_symm_apply E.toContinuousLinearMap).symm
  let line:=fun t:ℝ=>(t,g p)
  let φ:=fun t=>(e.symm (line t)).2
  have al:AnalyticAt ℝ line p.1:=analyticAt_id.prod analyticAt_const
  change AnalyticAt ℝ e.symm (line p.1) at inv
  have ag:AnalyticAt ℝ φ p.1:=(((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt (e.symm (line p.1))).comp inv).comp al
  have base:e.symm (line p.1)=p:=e.left_inv ps
  have il:∀ᶠ t in 𝓝 p.1,line t∈e.target:=al.continuousAt.eventually (e.open_target.mem_nhds (e.map_source ps))
  have back:∀ᶠ t in 𝓝 p.1,e.symm (line t)=(t,φ t) ∧ g (t,φ t)=g p:=by
    filter_upwards [il] with t ht
    have right:=e.right_inv ht
    have x:(e.symm (line t)).1=t:=congrArg Prod.fst right
    have v:e.symm (line t)=(t,φ t):=Prod.ext x rfl
    exact ⟨v,v ▸ (show g (e.symm (line t))=g p from congrArg Prod.snd right)⟩
  refine ⟨φ,ag,congrArg Prod.snd base,?_,back.mono fun _ h=>h.2⟩
  filter_upwards [e.open_source.mem_nhds ps,continuous_fst.continuousAt.eventually back] with w hw all
  constructor
  · intro eq
    have front:e w=line w.1:=Prod.ext rfl eq
    have agree:=e.left_inv hw
    rw [front] at agree
    exact (congrArg Prod.snd agree).symm
  · intro equal
    have eq:w=(w.1,φ w.1):=Prod.ext rfl equal
    exact (congrArg g eq).trans all.2
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.analytic_planar_level_is_an_analytic_vertical_graph

