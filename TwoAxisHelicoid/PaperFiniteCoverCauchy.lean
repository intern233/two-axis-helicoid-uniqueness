import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology

/-- A Cauchy sequence on a length covering converges whenever its projection has a limit in the covered domain. No completeness of that entire domain is required. -/
theorem covering_cauchy_converges_when_projection_converges {E B:Type*} [MetricSpace E] [MetricSpace B]
    (f:E→B) (cover:IsCoveringMap f)
    (short:∀ (x y:E) (r:ℝ),dist x y<r → ∃ K:Set E,IsPreconnected K ∧ x∈K ∧ y∈K ∧
      ∀ z∈K,dist (f x) (f z)<r) {s:ℕ→E} (cs:CauchySeq s) {b:B} (conv:Tendsto (f ∘ s) atTop (𝓝 b)):
      ∃ y,Tendsto s atTop (𝓝 y) := by
  obtain ⟨discrete,U,bin,op,_,H,proj⟩:=cover b
  let _ : DiscreteTopology (f ⁻¹' {b}) := discrete
  obtain ⟨r,rp,within⟩:=Metric.mem_nhds_iff.mp (op.mem_nhds bin)
  obtain ⟨n₀,baseTail⟩:=eventually_atTop.mp (conv (ball_mem_nhds b (half_pos rp)))
  obtain ⟨n₁,seqTail⟩:=Metric.cauchySeq_iff.mp cs (r/2) (half_pos rp)
  let N:=max n₀ n₁
  have base (n:ℕ) (hn:N≤n) : dist (f (s n)) b<r/2 := baseTail n ((le_max_left _ _).trans hn)
  have inU (n:ℕ) (hn:N≤n) : f (s n)∈U := within ((base n hn).trans (half_lt_self rp))
  let seed : f ⁻¹' U:=⟨s N,inU N le_rfl⟩
  let i: f ⁻¹' {b}:=(H seed).2
  have tag (n:ℕ) (hn:N≤n) : (H ⟨s n,inU n hn⟩).2=i := by
    have near:dist (s N) (s n)<r/2:=seqTail N (le_max_right _ _) n ((le_max_right _ _).trans hn)
    obtain ⟨K,conn,ks,kn,close⟩:=short (s N) (s n) (r/2) near
    have Ksub (z:K) : f z∈U := by
      apply within
      apply (dist_triangle (f z) (f (s N)) b).trans_lt
      have nearz:=close z z.property
      rw [dist_comm] at nearz
      linarith [base N le_rfl]
    let liftK:=fun z:K => (⟨z.val,Ksub z⟩ : f ⁻¹' U)
    have cont:Continuous liftK:=continuous_subtype_val.subtype_mk _
    let _ : PreconnectedSpace K:=Subtype.preconnectedSpace conn
    have fcont : Continuous (Prod.snd ∘ H ∘ liftK) := continuous_snd.comp (H.continuous.comp cont)
    exact isPreconnected_univ.constant fcont.continuousOn (mem_univ (⟨s n,kn⟩:K)) (mem_univ (⟨s N,ks⟩:K))
  let y : E:= (H.symm (⟨b,bin⟩,i)).val
  refine ⟨y,(Filter.tendsto_add_atTop_iff_nat N).mp ?_⟩
  let v:=fun n:ℕ => (⟨f (s (n+N)),inU _ (Nat.le_add_left _ _)⟩ : U)
  have lim:Tendsto v atTop (𝓝 ⟨b,bin⟩):=tendsto_subtype_rng.mpr (conv.comp (Filter.tendsto_add_atTop_nat N))
  have lprod:=lim.prodMk_nhds (tendsto_const_nhds (x:=i))
  have endlim:=continuous_subtype_val.continuousAt.tendsto.comp (H.symm.continuous.continuousAt.tendsto.comp lprod)
  apply endlim.congr' (Eventually.of_forall (fun n=>?_))
  let e : f ⁻¹' U:=⟨s (n+N),inU _ (Nat.le_add_left _ _)⟩
  have identify:H e=(v n,i):=Prod.ext (Subtype.ext (proj e)) (tag _ (Nat.le_add_left _ _))
  change (H.symm (v n,i)).val=s (n+N)
  rw [←identify,H.symm_apply_apply]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.covering_cauchy_converges_when_projection_converges
