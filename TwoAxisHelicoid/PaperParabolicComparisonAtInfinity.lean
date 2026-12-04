import TwoAxisHelicoid.PaperParabolicCompactTruncations
import Mathlib.Topology.Order.LocalExtr
import Mathlib.Topology.Order.Compact
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Complex

theorem parabolic_compare_unbounded {L α D:ℝ} (lp:1≤L) (ap:0≤α) (v:ℂ→ℝ)
    (cont:∀R,ContinuousOn v (parabolicTruncation L R α))
    (left:∀z∈parabolicTruncation L L α,v z≤0)
    (sides:∀z:ℂ,L≤z.re→|z.im|=z.re^(1+α)/2→v z≤0)
    (decay:∀z:ℂ,L≤z.re→|z.im|≤z.re^(1+α)/2→v z≤D/z.re)
    (interior:∀z:ℂ,L<z.re→|z.im|<z.re^(1+α)/2→¬IsLocalMax v z):
    ∀x:ℝ,L≤x→v (x:ℂ)≤0:=by
  intro x lx
  by_contra! pos
  obtain ⟨R,xr⟩:=exists_gt (max x (D/v (x:ℂ)))
  have xR:x<R:=(le_max_left ..).trans_lt xr
  have Rpos:0<R:=((zero_lt_one.trans_le lp).trans_le lx).trans xR
  have far:D/R<v (x:ℂ):=by
    have d:D/v (x:ℂ)<R:=(le_max_right ..).trans_lt xr
    apply (div_lt_iff₀ Rpos).mpr;simpa only [mul_comm R] using (div_lt_iff₀ pos).mp d
  let K:=parabolicTruncation L R α
  have center:(x:ℂ)∈K:=parabolicTruncation_axis ((zero_le_one.trans lp).trans lx) lx xR.le
  obtain ⟨z,hz,mx⟩:=(parabolicTruncation_compact (R:=R) lp ap).exists_isMaxOn ⟨(x:ℂ),center⟩ (cont R)
  have peak:v (x:ℂ)≤v z:=mx center
  have lo:L<z.re:=lt_of_le_of_ne hz.1 (fun e=>by
    have le:=left z ⟨hz.1,e.symm.le,hz.2.2⟩;linarith)
  have hi:z.re<R:=lt_of_le_of_ne hz.2.1 (fun e=>by
    have le:=decay z hz.1 hz.2.2;rw [e] at le;linarith)
  have sd:|z.im|<z.re^(1+α)/2:=lt_of_le_of_ne hz.2.2 (fun e=>by have h:=sides z hz.1 e;linarith)
  exact interior z lo sd (mx.isLocalMax (parabolicTruncation_nhds ap lo hi sd))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.parabolic_compare_unbounded
