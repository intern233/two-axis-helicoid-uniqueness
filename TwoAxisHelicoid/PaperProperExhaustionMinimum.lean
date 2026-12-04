import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology
open scoped Topology

/-- A nonnegative exhaustion on bounded sublevel sets keeps the infimum of
a superharmonic function on a compact core, provided arbitrarily small
strict local comparison is possible away from that core. The global
perturbation only needs a bound on each compact sublevel. -/
theorem minimum_on_compact_core_of_weak_superharmonic_exhaustion
    {M:Type*} [TopologicalSpace M] {h B T:M→ℝ}
    (ch:Continuous h) (cb:Continuous B) (ct:Continuous T)
    (bn:∀ q,0≤B q) (tn:∀ q,0≤T q)
    {K:Set M} (k:IsCompact K) (nonempty:K.Nonempty)
    {H:ℝ} (room:∃ p∈K,h p<H)
    (compact:∀ ε>0,∀ b<H,IsCompact {q|h q+ε*B q≤b})
    (comparison:∀ q∉K,h q<H→∀ ε>0,∀ δ>0,
      ¬IsLocalMin (fun w=>h w+ε*B w-δ*T w) q):
    ∃ q∈K,∀ p,h q≤h p := by
  obtain ⟨q,hq,minK⟩:=k.exists_isMinOn nonempty ch.continuousOn
  obtain ⟨p,hp,pH⟩:=room
  have qH: h q<H:=(minK hp).trans_lt pH
  refine ⟨q,hq,?_⟩
  intro y
  by_contra! lt
  let d:=(h q-h y)/4
  have dp:0<d:=div_pos (sub_pos.mpr lt) (by norm_num)
  let ε:=d/(B y+1)
  have den:0<B y+1:=by linarith [bn y]
  have ep:0<ε:=div_pos dp den
  have small:ε*B y<d:=by
    have eq:ε*(B y+1)=d:=div_mul_cancel₀ _ den.ne'
    nlinarith only [eq,ep]
  let f:=fun z=>h z+ε*B z
  have cf:Continuous f:=ch.add (continuous_const.mul cb)
  let b:=h q-d
  have bH:b<H:=by dsimp [b];linarith
  have yb:f y<b-d:=by dsimp [f,b,d] at *;linarith
  let E:={w|f w≤b}
  have ke:IsCompact E:=compact ε ep b bH
  have ye:y∈E:=by change f y≤b;linarith
  obtain ⟨z,hz,mx⟩:=ke.exists_isMaxOn ⟨y,ye⟩ ct.continuousOn
  let δ:=d/(T z+1)
  have dz:0<T z+1:=by linarith [tn z]
  have δp:0<δ:=div_pos dp dz
  have δt:δ*T z<d:=by
    have eq:δ*(T z+1)=d:=div_mul_cancel₀ _ dz.ne'
    nlinarith only [eq,δp]
  let F:=fun w=>f w-δ*T w
  have cF:Continuous F:=cf.sub (continuous_const.mul ct)
  obtain ⟨w,hw,mn⟩:=ke.exists_isMinOn ⟨y,ye⟩ cF.continuousOn
  have minFy:F w≤F y:=mn ye
  have fw:f w<b:=by
    have qt:=mul_le_mul_of_nonneg_left (mx hw) δp.le
    have yt:=mul_nonneg δp.le (tn y)
    dsimp only [F] at minFy
    linarith
  have hwb:h w<b:=(le_add_of_nonneg_right (mul_nonneg ep.le (bn w))).trans_lt fw
  have outside:w∉K:=fun wk=>by have bound:h q≤h w:=minK wk;dsimp only [b] at hwb;linarith
  have loMin:IsLocalMin F w:=by
    filter_upwards [cf.continuousAt.eventually (Iio_mem_nhds fw)] with v hv
    exact mn (show v∈E from le_of_lt hv)
  exact comparison w outside (hwb.trans bH) ε ep δ δp loMin

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.minimum_on_compact_core_of_weak_superharmonic_exhaustion
