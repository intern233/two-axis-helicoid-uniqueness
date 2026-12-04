import TwoAxisHelicoid.PaperSpinPlanarSmoothMorseChart
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology
open scoped Topology ContDiff

/-- A positive definite Hessian gives true smooth disk coordinates with
both Morse signs positive, including smoothness of the inverse chart. -/
theorem positive_hessian_has_smooth_disk_coordinates_at_origin {f:ℝ×ℝ→ℝ}
    (sm:∀ᶠ z in 𝓝 (0:ℝ×ℝ),ContDiffAt ℝ ∞ f z) (critical:fderiv ℝ f 0=0)
    (positive:∀ v:ℝ×ℝ,v≠0 → 0<fderiv ℝ (fderiv ℝ f) 0 v v) :
    ∃ e:OpenPartialHomeomorph (ℝ×ℝ) (ℝ×ℝ),(0:ℝ×ℝ)∈e.source ∧ e 0=0 ∧
      (∀ᶠ z in 𝓝 (0:ℝ×ℝ),ContDiffAt ℝ ∞ e z) ∧
      (∀ᶠ z in 𝓝 (0:ℝ×ℝ),ContDiffAt ℝ ∞ e.symm z) ∧
      ∀ᶠ z in 𝓝 (0:ℝ×ℝ), f z=f 0+(e z).1^2+(e z).2^2 := by
  obtain ⟨Q,sq,zero,agree⟩:=spin_planar_smooth_critical_taylor_bilinear sm critical
  let ex:ℝ×ℝ:=(1,0)
  let ey:ℝ×ℝ:=(0,1)
  let a:=fun z=>Q z ex ex
  let b:=fun z=>(Q z ex ey+Q z ey ex)/2
  let c:=fun z=>Q z ey ey
  have entry(v w:ℝ×ℝ):ContDiff ℝ ∞ (fun z=>Q z v w):=(sq.clm_apply contDiff_const).clm_apply contDiff_const
  have sb:ContDiff ℝ ∞ b:=((entry ex ey).add (entry ey ex)).div_const 2
  have expand(z v:ℝ×ℝ):Q z v v=a z*v.1^2+2*b z*v.1*v.2+c z*v.2^2:=by
    have TV:v=v.1 • ex+v.2 • ey:=by ext <;> simp [ex,ey]
    calc Q z v v=Q z (v.1 • ex+v.2 • ey) (v.1 • ex+v.2 • ey):=congrArg₂ (fun v w=>Q z v w) TV TV
         _=_:=by simp [a,b,c,map_add,map_smul,smul_eq_mul];ring
  have qp(v:ℝ×ℝ)(ne:v≠0):0<Q 0 v v:=by
    rw [zero]
    change 0<(1/2:ℝ)*fderiv ℝ (fderiv ℝ f) 0 v v
    exact mul_pos (by norm_num) (positive v ne)
  have ap:0<a 0:=qp ex (by simp [ex])
  let u:ℝ×ℝ:=(-(b 0/a 0),1)
  have qu:=qp u (by simp [u])
  rw [expand] at qu
  have identity:a 0*u.1^2+2*b 0*u.1*u.2+c 0*u.2^2=c 0-b 0^2/a 0:=by
    dsimp only [u];field_simp [ap.ne'];ring
  have dp:0<c 0-b 0^2/a 0:=identity ▸ qu
  obtain ⟨e,src,center,smooth,back,formula⟩:=spin_smooth_quadratic_coefficient_chart
    (entry ex ex) sb (entry ey ey) 1 1 (by norm_num) (by norm_num) (by simpa using ap) (by simpa using dp)
  refine ⟨e,src,center,smooth,back,?_⟩
  filter_upwards [agree,formula] with z algebra quad
  rw [algebra,expand]
  simpa only [one_mul,add_assoc] using congrArg (fun k:ℝ=>f 0+k) quad

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.positive_hessian_has_smooth_disk_coordinates_at_origin
