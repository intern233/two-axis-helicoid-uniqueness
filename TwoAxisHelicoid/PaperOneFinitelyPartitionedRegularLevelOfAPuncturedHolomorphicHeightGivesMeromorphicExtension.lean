import TwoAxisHelicoid.PaperAllButCountablyManyRealLevelsOnAPuncturedDiskSeparateExactComplexFibersByComponent
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology

/-- One real level with finitely many connected components determines
meromorphicity of a holomorphic complex height on a punctured disk,
provided only that the level avoids its countable critical heights.
A single connected level additionally gives injectivity on that entire
real level, including its remote ends. -/
theorem one_finitely_partitioned_regular_level_of_a_punctured_holomorphic_height_detects_its_meromorphic_extension
    {t:ℝ}(tp:0<t)(F:ℂ→ℂ)
    (an:AnalyticOnNhd ℂ F {z:ℂ|0<‖z‖ ∧ ‖z‖<t})
    (non:∃p q:{z:ℂ|0<‖z‖ ∧ ‖z‖<t},(F p).re≠(F q).re):
    let Ω:Set ℂ:={z|0<‖z‖ ∧ ‖z‖<t}
    let h:=fun z:Ω=>(F z).re
    ∃B:Set ℝ,B.Countable ∧ ∀c∉B,
      ((range (connectedComponent : (h ⁻¹' {c})→Set (h ⁻¹' {c}))).Finite→MeromorphicAt F 0) ∧
      (IsPreconnected (h ⁻¹' {c})→MeromorphicAt F 0 ∧ InjOn F {z:ℂ|z∈Ω ∧ (F z).re=c}):=by
  classical
  intro Ω h
  obtain ⟨B,count,sep⟩:=all_but_countably_many_levels_on_an_open_punctured_disk_separate_exact_complex_fibers_by_component tp F an non
  refine ⟨B,count,?_⟩
  intro c cb
  let T:=h ⁻¹' {c}
  let D:=fun p:T=>connectedComponent p
  have fromFin(fin:(range D).Finite):MeromorphicAt F 0:=by
    apply finite_valence_on_one_affine_interval_gives_meromorphicity_at_a_puncture tp F an (c:ℂ) I I_ne_zero (show (0:ℝ)<1 from zero_lt_one)
    intro y _
    let w:ℂ:=(c:ℂ)+I*(y:ℂ)
    have re:w.re=c:=by simp [w]
    let Z:Set ℂ:={z|0<‖z‖ ∧ ‖z‖< min t t ∧ F z=w}
    let p:Z→T:=fun x=>⟨⟨x.val,x.property.1,x.property.2.1.trans_le (min_le_left _ _)⟩,(congrArg Complex.re x.property.2.2).trans re⟩
    let j:Z→(range D):=fun x=>⟨D (p x),mem_range_self _⟩
    have inj:Injective j:=by
      intro x y same
      have comp:D (p x)=D (p y):=congrArg Subtype.val same
      have near:p y∈connectedComponent (p x):=by change p y∈D (p x);rw [comp];exact mem_connectedComponent
      have eq:=sep c cb (p x) (p y) (congrArg Complex.im (x.property.2.2.trans y.property.2.2.symm)) near
      exact Subtype.ext (congrArg (fun b:T=>b.val.val) eq)
    let _:Finite (range D):=fin.to_subtype
    let _:Finite Z:=Finite.of_injective j inj
    exact ⟨t,tp,Set.toFinite Z⟩
  refine ⟨fromFin,?_⟩
  intro pre
  let _:PreconnectedSpace T:=isPreconnected_iff_preconnectedSpace.mp pre
  have full (p:T):D p=univ:=by
    change connectedComponent p=univ
    rw [←connectedComponentIn_univ]
    exact isPreconnected_univ.connectedComponentIn (mem_univ p)
  have finiteD:(range D).Finite:=(finite_singleton (univ:Set T)).subset (by rintro _ ⟨p,rfl⟩;exact full p)
  refine ⟨fromFin finiteD,?_⟩
  intro x hx y hy eq
  let p:T:=⟨⟨x,hx.1⟩,hx.2⟩
  let q:T:=⟨⟨y,hy.1⟩,hy.2⟩
  have near:q∈connectedComponent p:=by change q∈D p;rw [full p];exact mem_univ q
  exact congrArg (fun b:T=>b.val.val) (sep c cb p q (congrArg Complex.im eq) near)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.one_finitely_partitioned_regular_level_of_a_punctured_holomorphic_height_detects_its_meromorphic_extension
