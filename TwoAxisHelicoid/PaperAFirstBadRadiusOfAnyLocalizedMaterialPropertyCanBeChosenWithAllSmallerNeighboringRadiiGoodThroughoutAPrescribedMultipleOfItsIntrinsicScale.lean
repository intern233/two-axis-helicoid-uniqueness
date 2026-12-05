import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Metric Filter Topology
/-- A near-minimizer among the admissible radii gives a bad sample surrounded
by good lower scales. The distance already spent is charged against twice the
remaining radius, which keeps every smaller competitor in the original window. -/
theorem a_bad_material_radius_with_a_local_positive_lower_scale_has_a_nearby_bad_radius_whose_half_scales_are_good_throughout_a_prescribed_neighborhood
    {M:Type*}[PseudoMetricSpace M](bad:M→ℝ→Prop)(p:M){R C:ℝ}(rp:0<R)(cp:0≤C)(start:bad p R)
    (localBound:∃e>0,∀y:M,dist y p≤2*C*R→∀s>0,bad y s→e≤s):
    ∃y:M,∃r>0,r≤R ∧ bad y r ∧ dist y p+2*C*r≤2*C*R ∧
      ∀x:M,dist x y≤C*r→∀u>0,u≤r/2→¬bad x u := by
  classical
  obtain ⟨e,ep,low⟩:=localBound
  let T: Set ℝ:={r|0<r ∧ r≤R ∧ ∃y:M,bad y r ∧ dist y p+2*C*r≤2*C*R}
  have init:R∈T:=⟨rp,le_rfl,p,start,by rw [dist_self,zero_add]⟩
  have inhabited:T.Nonempty:=⟨R,init⟩
  have bounded:e∈lowerBounds T:=by
    rintro r ⟨pos,_,y,failed,near⟩
    exact low y (by linarith only [near,mul_nonneg (mul_nonneg (by norm_num:0≤(2:ℝ)) cp) pos.le]) r pos failed
  have floor:e≤sInf T:=le_csInf inhabited bounded
  have room:sInf T<2*sInf T:=by linarith only [floor,ep]
  obtain ⟨r,hin,close⟩:=exists_lt_of_csInf_lt inhabited room
  obtain ⟨pos,rR,y,fail,cap⟩:=hin
  refine ⟨y,r,pos,rR,fail,cap,?_⟩
  intro x xy u up small badx
  have mem:u∈T:=by
    refine ⟨up,(by linarith only [small,pos,rR]),x,badx,?_⟩
    linarith only [dist_triangle x y p,xy,cap,mul_le_mul_of_nonneg_left small (mul_nonneg (by norm_num:0≤(2:ℝ)) cp)]
  have lower:=csInf_le (show BddBelow T from ⟨e,bounded⟩) mem
  linarith only [lower,close,small]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_bad_material_radius_with_a_local_positive_lower_scale_has_a_nearby_bad_radius_whose_half_scales_are_good_throughout_a_prescribed_neighborhood
