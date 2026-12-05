import TwoAxisHelicoid.PaperCompactTransverseRoot
import Mathlib.Analysis.Calculus.MeanValue
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology

/-- On a compact connected set of possible base points, a uniformly
positive directional derivative lets one solve the same physical
height by a single continuous displacement in that direction. Points
of the prescribed level in the base set all lie on a single component
in the larger parameter domain. -/
theorem directional_height_control_connects_all_equal_value_points_of_a_compact_connected_base
    (F:ℂ→ℝ)(U K:Set ℂ)(ck:IsCompact K)(conn:IsPreconnected K)(v:ℂ)
    {a d c:ℝ}(ap:0<a)(dp:d≠0)
    (inside:∀t∈Icc (-a) a,∀q∈K,q+t • v∈U)
    (reg:∀z∈U,DifferentiableAt ℝ F z)
    (direction:∀z∈U,|1-fderiv ℝ F z v/d|≤1/2)
    (center:∀q∈K,|(F q-c)/d|≤a/2)
    (p q:ℂ)(pk:p∈K)(qk:q∈K)(pv:F p=c)(qv:F q=c):
    q∈connectedComponentIn {w:ℂ|w∈U ∧ F w=c} p:=by
  let η:=fun (t : ℝ × ℂ) =>t.2+t.1 • v
  let Z:=fun (t : ℝ × ℂ) =>t.1-(F (η t)-c)/d
  have eta:Continuous η:=continuous_snd.add (continuous_fst.smul continuous_const)
  have maps:MapsTo η (Icc (-a) a ×ˢ K) U:=fun x hx=>inside _ hx.1 _ hx.2
  have cf:ContinuousOn F U:=fun y hy=>(reg y hy).continuousAt.continuousWithinAt
  have comp:ContinuousOn (fun t=>F (η t)) (Icc (-a) a ×ˢ K):=cf.comp eta.continuousOn maps
  have cz:ContinuousOn Z (Icc (-a) a ×ˢ K):=continuous_fst.continuousOn.sub ((comp.sub continuousOn_const).div_const d)
  have initial(y:ℂ)(yk:y∈K):|Z (0,y)|≤a/2:=by simpa [Z,η] using center y yk
  have lip(y:ℂ)(yk:y∈K)(s:ℝ)(sI:s∈Icc (-a) a)(t:ℝ)(tI:t∈Icc (-a) a):|Z (s,y)-Z (t,y)|≤1/2*|s-t|:=by
    have diff(r:ℝ)(rI:r∈Icc (-a) a):HasDerivAt (fun t=>Z (t,y)) (1-fderiv ℝ F (y+r • v) v/d) r:=by
      have line:HasDerivAt (fun t:ℝ=>y+t • v) v r:=by simpa only [one_smul,id_eq] using (((hasDerivAt_id r).smul_const v).const_add y)
      exact (hasDerivAt_id r).sub ((((reg _ (inside r rI y yk)).hasFDerivAt.comp_hasDerivAt r line).sub_const c).div_const d)
    have bnd:= (convex_Icc (-a) a).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f:=fun t=>Z (t,y)) (f':=fun t=>1-fderiv ℝ F (y+t • v) v/d)
      (fun r hr=>(diff r hr).hasDerivWithinAt) (fun r hr=>by simpa only [Real.norm_eq_abs] using direction _ (inside r hr y yk)) tI sI
    simpa only [Real.norm_eq_abs] using bnd
  obtain ⟨u,cu,zeros⟩:=compact_transverse_contraction_root ck ap.le Z cz initial lip
  let G:=fun y:ℂ=>y+u y • v
  have comparison(y:ℂ)(yk:y∈K):F (G y)=c:=by
    have h: u y-(F (G y)-c)/d=u y:=(zeros y yk).2.1
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp (by linarith: (F (G y)-c)/d=0)).resolve_right dp)
  have members(y:ℂ)(yk:y∈K):G y∈{w:ℂ|w∈U ∧ F w=c}:=⟨inside _ (zeros y yk).1 _ yk,comparison y yk⟩
  have fixed(y:ℂ)(yk:y∈K)(yy:F y=c):G y=y:=by
    have su:= (zeros y yk).2.2 0 ⟨by linarith,ap.le⟩ (by simp [Z,η,yy])
    simp [G,←su]
  have ct:ContinuousOn G K:=continuous_id.continuousOn.add (cu.smul continuousOn_const)
  have sub:G '' K⊆{w:ℂ|w∈U ∧ F w=c}:=by rintro _ ⟨y,hy,rfl⟩; exact members _ hy
  exact (conn.image G ct).subset_connectedComponentIn ⟨p,pk,fixed p pk pv⟩ sub ⟨q,qk,fixed q qk qv⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.directional_height_control_connects_all_equal_value_points_of_a_compact_connected_base
