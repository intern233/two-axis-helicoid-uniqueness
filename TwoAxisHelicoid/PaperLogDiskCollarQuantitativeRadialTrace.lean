import TwoAxisHelicoid.PaperLogDiskCollarContinuousExtension
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Metric
open scoped Topology ComplexConjugate NNReal

/-- Uniform radial speed all the way down to the true boundary trace.
The constant and strip width depend only on the two defect bounds. -/
theorem log_disk_collar_radial_speed_to_its_trace {u:ℂ→ℂ}{A C:ℝ}
    (ap:0<A)(cp:0<C)
    (an:∀z:ℂ,0<z.re→z.re<A→AnalyticAt ℂ u z)
    (unit:∀z:ℂ,0<z.re→z.re<A→‖u z‖<1)
    (defect:∀z:ℂ,0<z.re→z.re<A→1-‖u z‖≤C*z.re)
    {v:ℂ}(limit:Tendsto (fun x:ℝ=>u (x:ℂ)) (𝓝[>] (0:ℝ)) (𝓝 v))
    {x:ℝ}(xp:0<x)(xs:x<min (A/2) (1/(2*C))):dist (u (x:ℂ)) v≤32*C*x:=by
  let t:=min (A/2) (1/(2*C))
  have tp:0<t:=lt_min (by positivity) (by positivity)
  have small:t≤A/2:=min_le_left _ _
  have ta:t<A:=by linarith
  let U:Set ℂ:={z|0<z.re ∧ z.re<t}
  have cv:Convex ℝ U:=(convex_halfSpace_re_gt (0:ℝ)).inter (convex_halfSpace_re_lt t)
  let K:ℝ≥0:=⟨32*C,by positivity⟩
  have lip:LipschitzOnWith K u U:=cv.lipschitzOnWith_of_nnnorm_deriv_le (fun x hx=>
    (an _ hx.1 (hx.2.trans ta)).differentiableAt) (fun x hx=>by
      have bt:x.re<1/(2*C):=hx.2.trans_le (min_le_right _ _)
      have bx:=(lt_div_iff₀ (by positivity:0<2*C)).mp bt
      exact collar_derivative_of_linear_disk_defect an unit defect hx.1 (hx.2.trans_le small)
        (by linarith [defect x hx.1 (hx.2.trans ta)]))
  have near:∀ᶠ y in 𝓝[>] (0:ℝ),0<y ∧ y<t:=
    Filter.Eventually.and self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds tp))
  have bound:∀ᶠ (y:ℝ) in 𝓝[>] (0:ℝ),dist (u (x:ℂ)) (u (y:ℂ))≤32*C*dist x y:=by
    filter_upwards [near] with y hy
    have xx:(x:ℂ)∈U:=⟨xp,xs⟩
    have yy:(y:ℂ)∈U:=⟨hy.1,hy.2⟩
    have raw:=lip.dist_le_mul _ xx _ yy
    change dist (u (x:ℂ)) (u (y:ℂ))≤32*C*dist (x:ℂ) (y:ℂ) at raw
    simpa only [Complex.isometry_ofReal.dist_eq] using raw
  have lhs:=tendsto_const_nhds.dist limit (a:=(u (x:ℂ)))
  have yr:Tendsto id (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ)):=nhdsWithin_le_nhds
  have rhs:Tendsto (fun y:ℝ=>32*C*dist x y) (𝓝[>] (0:ℝ)) (𝓝 (32*C*dist x 0)):=
    (tendsto_const_nhds.dist yr).const_mul _
  simpa only [Real.dist_eq,sub_zero,abs_of_pos xp] using le_of_tendsto_of_tendsto lhs rhs bound
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.log_disk_collar_radial_speed_to_its_trace
