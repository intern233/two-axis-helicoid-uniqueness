import TwoAxisHelicoid.LocalMinimumLaplacian
import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology
open scoped Topology

/-- The logarithmic minimum principle across one puncture. Only the truncated
closed shells must be compact. The test for an interior minimum is relative to
the actual set and uses every strictly positive perturbation. -/
theorem punctured_shell_minimum {P:Type*} [TopologicalSpace P] (F:Set P)
    (S H:P→ℝ) (sc:Continuous S) (hc:Continuous H) {R L b:ℝ}
    (compact:∀ r:ℝ,0<r → IsCompact {y:P | y∈F ∧ r≤S y ∧ S y≤R})
    (lower:∀ y∈F,0<S y → S y≤R → L≤H y)
    (boundary:∀ y∈F,S y=R → b≤H y)
    (interior:∀ ε:ℝ,0<ε → ∀ y∈F,0<S y → S y<R →
      ¬IsLocalMinOn (fun q=>H q-ε*(Real.log (S q)+S q)) F y) :
    ∀ x∈F,0<S x → S x≤R → b≤H x := by
  intro x xf xp xr
  by_contra! bad
  let B:=fun t:ℝ=>Real.log t+t
  let D:=B R-B (S x)
  let ε:=(b-H x)/(2*(|D|+1))
  have ep:0<ε:=div_pos (sub_pos.mpr bad) (by positivity)
  let W:=fun y:P=>H y+ε*(B R-B (S y))
  have wx:W x<b:=by
    have de:D≤|D|+1:=(le_abs_self _).trans (by linarith)
    have eq:ε*(|D|+1)=(b-H x)/2:=by dsimp [ε]; field_simp
    change H x+ε*D<b
    linarith [mul_le_mul_of_nonneg_left de ep.le]
  let t:=B R-R-(b-L+1)/ε
  let r:=min (S x) (Real.exp t)
  have rp:0<r:=lt_min xp (Real.exp_pos _)
  let K:Set P:={y:P | y∈F ∧ r≤S y ∧ S y≤R}
  have xK:x∈K:=⟨xf,min_le_left ..,xr⟩
  have wc:ContinuousOn W K:=by
    apply hc.continuousOn.add (continuousOn_const.mul (continuousOn_const.sub ?_))
    apply ContinuousOn.add _ sc.continuousOn
    exact fun q hq => ((Real.continuousAt_log (rp.trans_le hq.2.1).ne').comp sc.continuousAt).continuousWithinAt
  obtain ⟨q,qk,hmin⟩:=(compact r rp).exists_isMinOn ⟨x,xK⟩ wc
  have qw:W q<b:=(hmin xK).trans_lt wx
  obtain ⟨qf,qr,qR⟩:=qk
  have qp:=rp.trans_le qr
  have strictOuter:S q<R:=by
    apply lt_of_le_of_ne qR
    intro e
    have be:=boundary q qf e
    exact (not_lt_of_ge be) (by simpa [W,e] using qw)
  have strictInner:r<S q:=by
    apply lt_of_le_of_ne qr
    intro e
    have lc:Real.log (S q)≤t:=by
      rw [←Real.log_exp t]
      exact Real.log_le_log qp (e ▸ min_le_right (S x) (Real.exp t))
    have v:(b-L+1)/ε≤B R-B (S q):=by
      change Real.log (S q)≤B R-R-(b-L+1)/ε at lc
      dsimp only [B] at lc ⊢
      linarith
    have v':b-L+1≤(B R-B (S q))*ε:=(div_le_iff₀ ep).mp v
    have lo:=lower q qf qp qR
    change H q+ε*(B R-B (S q))<b at qw
    linarith only [qw,lo,show b-L+1≤ε*(B R-B (S q)) by rwa [mul_comm] at v']
  apply interior ε ep q qf qp strictOuter
  have left : ∀ᶠ v in 𝓝[F] q,r<S v :=
    ((sc.continuousAt.eventually (lt_mem_nhds strictInner))).filter_mono nhdsWithin_le_nhds
  have right : ∀ᶠ v in 𝓝[F] q,S v<R :=
    ((sc.continuousAt.eventually (gt_mem_nhds strictOuter))).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,left,right] with y yf yl yr
  have ym:=hmin (show y∈K from ⟨yf,yl.le,yr.le⟩)
  change H q+ε*(B R-B (S q))≤H y+ε*(B R-B (S y)) at ym
  change H q-ε*B (S q)≤H y-ε*B (S y)
  linarith only [ym]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.punctured_shell_minimum

