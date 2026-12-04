import TwoAxisHelicoid.PaperParabolicSeparationOperator
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Complex
variable {f g:ℂ→ℝ} {z:ℂ}

theorem parabolicD_add (i:Fin 2) (df:DifferentiableAt ℝ f z) (dg:DifferentiableAt ℝ g z):
    parabolicD i (fun w=>f w+g w) z=parabolicD i f z+parabolicD i g z:=by
  unfold parabolicD;rw [fderiv_fun_add df dg];rfl

theorem parabolicD_sub (i:Fin 2) (df:DifferentiableAt ℝ f z) (dg:DifferentiableAt ℝ g z):
    parabolicD i (fun w=>f w-g w) z=parabolicD i f z-parabolicD i g z:=by
  unfold parabolicD;rw [fderiv_fun_sub df dg];rfl

theorem parabolicD_mul (i:Fin 2) (df:DifferentiableAt ℝ f z) (dg:DifferentiableAt ℝ g z):
    parabolicD i (fun w=>f w*g w) z=f z*parabolicD i g z+g z*parabolicD i f z:=by
  unfold parabolicD;rw [fderiv_fun_mul df dg];rfl

theorem parabolicD_scale (i:Fin 2) (c:ℝ) (df:DifferentiableAt ℝ f z):parabolicD i (fun w=>c*f w) z=c*parabolicD i f z:=by
  unfold parabolicD;rw [fderiv_const_mul df c];rfl

theorem parabolicD_rad (i:Fin 2) (p:ℝ) (z:ℂ) (nz:z≠0):
    parabolicD i (parabolicRad p) z=p*(z.re*(parabolicBasis i).re+z.im*(parabolicBasis i).im)*parabolicRad (p-2) z:=by
  let G:=fun w:ℂ=>w.re^2+w.im^2
  have q:0<G z:=by change 0<z.re^2+z.im^2;rw [parabolic_sq];exact sq_pos_of_pos (norm_pos_iff.mpr nz)
  have dg:=((Complex.reCLM.hasFDerivAt (x:=z)).pow 2).add ((Complex.imCLM.hasFDerivAt (x:=z)).pow 2)
  have dd:=dg.rpow_const (p:=p/2) (Or.inl q.ne')
  unfold parabolicD
  rw [show fderiv ℝ (parabolicRad p) z=_ from dd.fderiv]
  change (p/2*(G z)^(p/2-1))*((2 • z.re^(2-1:ℕ))*(parabolicBasis i).re+(2 • z.im^(2-1:ℕ))*(parabolicBasis i).im)=_
  change _=p*(z.re*(parabolicBasis i).re+z.im*(parabolicBasis i).im)*(G z)^((p-2)/2)
  rw [show (p-2)/2=p/2-1 by ring]
  norm_num;ring

theorem parabolicD_mono_x (i j:ℕ) (p:ℝ) (z:ℂ) (nz:z≠0):
    parabolicD 0 (parabolicMono i j p) z=(i:ℝ)*parabolicMono (i-1) j p z+p*parabolicMono (i+1) j (p-2) z:=by
  have xd: DifferentiableAt ℝ (fun w:ℂ=>w.re^i) z:=Complex.reCLM.differentiableAt.pow _
  have yd: DifferentiableAt ℝ (fun w:ℂ=>w.im^j) z:=Complex.imCLM.differentiableAt.pow _
  unfold parabolicMono
  rw [parabolicD_mul (f:=fun w:ℂ=>w.re^i*w.im^j) 0 (xd.mul yd) ((parabolicRad_smooth p nz).differentiableAt (by simp)),parabolicD_mul 0 xd yd,parabolicD_rad _ _ _ nz]
  have ex:parabolicD 0 (fun w:ℂ=>w.re^i) z=(i:ℝ)*z.re^(i-1):=by
    unfold parabolicD;rw [show fderiv ℝ (fun w:ℂ=>w.re^i) z=_ from (Complex.reCLM.hasFDerivAt.pow i).fderiv]
    simp [parabolicBasis,nsmul_eq_mul]
  have ey:parabolicD 0 (fun w:ℂ=>w.im^j) z=0:=by
    unfold parabolicD;rw [show fderiv ℝ (fun w:ℂ=>w.im^j) z=_ from (Complex.imCLM.hasFDerivAt.pow j).fderiv]
    simp [parabolicBasis]
  rw [ex,ey,pow_succ];simp [parabolicBasis];ring

theorem parabolicD_mono_y (i j:ℕ) (p:ℝ) (z:ℂ) (nz:z≠0):
    parabolicD 1 (parabolicMono i j p) z=(j:ℝ)*parabolicMono i (j-1) p z+p*parabolicMono i (j+1) (p-2) z:=by
  have xd: DifferentiableAt ℝ (fun w:ℂ=>w.re^i) z:=Complex.reCLM.differentiableAt.pow _
  have yd: DifferentiableAt ℝ (fun w:ℂ=>w.im^j) z:=Complex.imCLM.differentiableAt.pow _
  unfold parabolicMono
  rw [parabolicD_mul (f:=fun w:ℂ=>w.re^i*w.im^j) 1 (xd.mul yd) ((parabolicRad_smooth p nz).differentiableAt (by simp)),parabolicD_mul 1 xd yd,parabolicD_rad _ _ _ nz]
  have ex:parabolicD 1 (fun w:ℂ=>w.re^i) z=0:=by
    unfold parabolicD;rw [show fderiv ℝ (fun w:ℂ=>w.re^i) z=_ from (Complex.reCLM.hasFDerivAt.pow i).fderiv]
    simp [parabolicBasis]
  have ey:parabolicD 1 (fun w:ℂ=>w.im^j) z=(j:ℝ)*z.im^(j-1):=by
    unfold parabolicD;rw [show fderiv ℝ (fun w:ℂ=>w.im^j) z=_ from (Complex.imCLM.hasFDerivAt.pow j).fderiv]
    simp [parabolicBasis,nsmul_eq_mul]
  rw [ex,ey,pow_succ];simp [parabolicBasis];ring
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.parabolicD_mono_x
#print axioms TwoAxisHelicoid.Paper.parabolicD_mono_y
