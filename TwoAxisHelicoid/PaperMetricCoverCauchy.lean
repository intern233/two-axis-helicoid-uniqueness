import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology

/-- Completeness lifts through a covering when points at distance below `r`
can be joined by a connected set projecting into the base `r`-ball. This
is the length-space property of a Riemannian local isometry. -/
theorem covering_complete_of_short_connected_sets {E B:Type*} [MetricSpace E] [MetricSpace B]
    [CompleteSpace B] (f:E→B) (cover:IsCoveringMap f)
    (short:∀ (x y:E) (r:ℝ),dist x y<r → ∃ K:Set E,IsPreconnected K ∧ x∈K ∧ y∈K ∧
      ∀ z∈K,dist (f x) (f z)<r) : CompleteSpace E := by
  have contraction:LipschitzWith 1 f:=by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [NNReal.coe_one,one_mul]
    by_contra! gt
    let r:=(dist x y+dist (f x) (f y))/2
    have first:dist x y<r:=by dsimp [r];linarith
    obtain ⟨_,_,_,mem,close⟩:=short x y r first
    have last:=close y mem
    dsimp [r] at last
    linarith
  apply Metric.complete_of_cauchySeq_tendsto
  intro s cs
  have projected : CauchySeq (f ∘ s) := contraction.uniformContinuous.comp_cauchySeq cs
  obtain ⟨b,conv⟩:=cauchySeq_tendsto_of_complete projected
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
