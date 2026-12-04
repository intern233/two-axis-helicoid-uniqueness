import TwoAxisHelicoid.PaperCylindricalLogGraph
import Mathlib.Topology.Instances.Real.Lemmas

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Complex
open scoped Topology

def horizontalRadiusSq (p:Fin 3→ℝ) : ℝ:=p 0^2+p 1^2

private theorem continuous_rsq : Continuous horizontalRadiusSq:=
  ((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)

private theorem compact_cylinder {F:Set (Fin 3→ℝ)} (cl:IsClosed F)
    {R H:ℝ} (lower:∀p∈F,0≤p 2) :
    IsCompact {p:Fin 3→ℝ | p∈F ∧ horizontalRadiusSq p≤R ∧ p 2≤H}:=by
  let B:=|R|+|H|+2
  apply (isCompact_Icc (α:=Fin 3→ℝ) (a:=fun _=> -B) (b:=fun _=>B)).of_isClosed_subset
  · exact cl.inter ((isClosed_le continuous_rsq continuous_const).inter (isClosed_le (continuous_apply 2) continuous_const))
  · intro p hp
    obtain ⟨pf,pr,ph⟩:=hp
    have pl:=lower p pf
    have bR:=le_abs_self R
    have bH:=le_abs_self H
    change p 0^2+p 1^2≤R at pr
    have bd (v:ℝ) (sv:v^2≤R) : -B≤v ∧ v≤B:=by
      dsimp [B]; constructor <;> nlinarith [sq_nonneg (v-1/2),sq_nonneg (v+1/2),abs_nonneg H]
    have p0:=bd (p 0) (by nlinarith [sq_nonneg (p 1)])
    have p1:=bd (p 1) (by nlinarith [sq_nonneg (p 0)])
    have p2: -B≤p 2 ∧ p 2≤B:=by dsimp [B]; constructor <;> linarith [abs_nonneg R,abs_nonneg H]
    exact ⟨fun j=>by fin_cases j <;> first | exact p0.1 | exact p1.1 | exact p2.1,
           fun j=>by fin_cases j <;> first | exact p0.2 | exact p1.2 | exact p2.2⟩

/-- A closed nonempty set strictly above the plane and accumulating in height
at zero admits a genuine first contact with a small logarithmic graph outside
the cylinder of squared radius two. -/
theorem closed_set_above_zero_has_log_graph_contact {F:Set (Fin 3→ℝ)} (cl:IsClosed F)
    (positive:∀p∈F,0<p 2) (low:∀ b:ℝ,0<b → ∃p∈F,p 2<b) :
    ∃ ε:ℝ,0<ε ∧ ε≤1/4 ∧ ∃q∈F,2<horizontalRadiusSq q ∧
      IsLocalMinOn (fun p:Fin 3→ℝ=>p 2+ε*Real.log (horizontalRadiusSq p-1)) F q:=by
  let Q:=horizontalRadiusSq
  have lower (p) (pf:p∈F):0≤p 2:=(positive p pf).le
  let K:Set (Fin 3→ℝ):={p|p∈F ∧ Q p≤2 ∧ p 2≤1}
  have gap:∃ b:ℝ,0<b ∧ ∀p∈F,Q p≤2 → b≤p 2:=by
    by_cases s:K.Nonempty
    · obtain ⟨q,qk,minq⟩:=(compact_cylinder (R:=2) (H:=1) cl lower).exists_isMinOn s (continuous_apply 2).continuousOn
      refine ⟨min 1 (q 2),lt_min one_pos (positive q qk.1),?_⟩
      intro p pf pr
      by_cases h:p 2≤1
      · exact (min_le_right ..).trans (minq (show p∈K from ⟨pf,pr,h⟩))
      · exact (min_le_left ..).trans (le_of_not_ge h)
    · refine ⟨1,one_pos,fun p pf pr=>?_⟩
      by_contra! h
      exact s ⟨p,pf,pr,h.le⟩
  obtain ⟨b,bp,gap⟩:=gap
  obtain ⟨x,xf,xb⟩:=low b bp
  have xr:2<Q x:=lt_of_not_ge (fun k=>xb.not_ge (gap x xf k))
  let d:=Real.log (Q x-1)
  have dn:0≤d:=Real.log_nonneg (by linarith)
  let ε:=min (1/4:ℝ) ((b-x 2)/(2*(d+1)))
  have ep:0<ε:=lt_min (by norm_num) (div_pos (sub_pos.mpr xb) (by linarith))
  let W:=fun p:Fin 3→ℝ=>p 2+ε*Real.log (Q p-1)
  have wx:W x<b:=by
    have e:= (le_div_iff₀ (show 0<2*(d+1) by linarith)).mp (min_le_right (1/4:ℝ) ((b-x 2)/(2*(d+1))))
    change ε*(2*(d+1))≤b-x 2 at e
    change x 2+ε*d<b
    linarith only [show 2*(ε*d)+2*ε≤b-x 2 by linarith only [e],ep,xb]
  let R:=Real.exp (b/ε)+1
  have innerBounds (p) (pf:p∈F) (pr:2≤Q p) (w:W p<b) : p 2<b ∧ Q p<R:=by
    have nn:0≤Real.log (Q p-1):=Real.log_nonneg (by linarith)
    change p 2+ε*Real.log (Q p-1)<b at w
    have sm:Real.log (Q p-1)<b/ε:=(lt_div_iff₀ ep).mpr (by nlinarith only [lower p pf,w])
    have hh:=Real.exp_lt_exp.mpr sm
    rw [Real.exp_log (by linarith : 0<Q p-1)] at hh
    exact ⟨by linarith [mul_nonneg ep.le nn],by dsimp [R];linarith⟩
  let A:Set (Fin 3→ℝ):={p|p∈F ∧ Q p≤R ∧ p 2≤b}
  let J:=A ∩ {p:Fin 3→ℝ | 2≤Q p}
  have cj:IsCompact J:=(compact_cylinder (R:=R) (H:=b) cl lower).inter_right (isClosed_le continuous_const continuous_rsq)
  have xw:=innerBounds x xf xr.le wx
  have xj:x∈J:=⟨⟨xf,xw.2.le,xw.1.le⟩,xr.le⟩
  have wc:ContinuousOn W J:=by
    apply (continuous_apply 2).continuousOn.add (continuousOn_const.mul ?_)
    intro p pj
    have cq:ContinuousAt (fun y=>Q y-1) p:=continuous_rsq.continuousAt.sub continuousAt_const
    exact ((Real.continuousAt_log (by linarith [show 2≤Q p from pj.2] : Q p-1≠0)).comp (f:=fun y=>Q y-1) cq).continuousWithinAt
  obtain ⟨q,qj,minq⟩:=cj.exists_isMinOn ⟨x,xj⟩ wc
  have qw:W q<b:=(minq xj).trans_lt wx
  have qf:=qj.1.1
  have qr:2<Q q:=by
    apply lt_of_le_of_ne qj.2
    intro eq
    have h:=gap q qf eq.ge
    have e:Q q-1=1:=by linarith
    exact (not_lt_of_ge h) (by simpa [W,e] using qw)
  have bounds:=innerBounds q qf qr.le qw
  refine ⟨ε,ep,min_le_left ..,q,qf,qr,?_⟩
  have cQ:Continuous Q:=continuous_rsq
  have openJ:IsOpen {p:Fin 3→ℝ | 2<Q p ∧ Q p<R ∧ p 2<b}:=
    (isOpen_lt continuous_const cQ).inter ((isOpen_lt cQ continuous_const).inter (isOpen_lt (continuous_apply 2) continuous_const))
  have ns:=openJ.mem_nhds (show q∈{p:Fin 3→ℝ | 2<Q p ∧ Q p<R ∧ p 2<b} from ⟨qr,bounds.2,bounds.1⟩)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds ns] with p pf pp
  exact minq (show p∈J from ⟨⟨pf,pp.2.1.le,pp.2.2.le⟩,pp.1.le⟩)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.closed_set_above_zero_has_log_graph_contact

