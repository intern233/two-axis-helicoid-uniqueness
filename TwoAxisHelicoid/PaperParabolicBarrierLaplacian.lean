import TwoAxisHelicoid.PaperParabolicMonomialJets
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Complex
open ParabolicPotential
def parabolicLap (f:ℂ→ℝ) (z:ℂ):ℝ:=parabolicD 0 (parabolicD 0 f) z+parabolicD 1 (parabolicD 1 f) z

theorem parabolicRad_step (p:ℝ) {z:ℂ} (nz:z≠0):(z.re^2+z.im^2)*parabolicRad (p-2) z=parabolicRad p z:=by
  rw [parabolic_sq,parabolicRad_norm,parabolicRad_norm,←Real.rpow_natCast,←Real.rpow_add (norm_pos_iff.mpr nz)]
  congr 1;norm_num

theorem parabolicLap_xrad (p:ℝ) {z:ℂ} (nz:z≠0):parabolicLap (parabolicMono 1 0 p) z=p*(p+2)*z.re*parabolicRad (p-2) z:=by
  let e:=mono 1 0 p
  change parabolicD 0 (parabolicD 0 e.eval) z+parabolicD 1 (parabolicD 1 e.eval) z=_
  rw [e.eval_second _ _ nz,e.eval_second _ _ nz]
  norm_num [e,differentiate,ParabolicPotential.eval,parabolicMono]
  linear_combination (p*(p-2)*z.re)*parabolicRad_step (p-2) nz

theorem parabolicLap_yyrad (p:ℝ) {z:ℂ} (nz:z≠0):parabolicLap (parabolicMono 0 2 p) z=
    2*parabolicRad p z+p*(p+4)*z.im^2*parabolicRad (p-2) z:=by
  let e:=mono 0 2 p
  change parabolicD 0 (parabolicD 0 e.eval) z+parabolicD 1 (parabolicD 1 e.eval) z=_
  rw [e.eval_second _ _ nz,e.eval_second _ _ nz]
  norm_num [e,differentiate,ParabolicPotential.eval,parabolicMono]
  linear_combination (p*(p-2)*z.im^2)*parabolicRad_step (p-2) nz

theorem parabolicLap_potential (e:ParabolicPotential) {z:ℂ} (nz:z≠0):
    parabolicLap e.eval z=((e.differentiate 0).differentiate 0).eval z+((e.differentiate 1).differentiate 1).eval z:=by
  rw [parabolicLap,e.eval_second,e.eval_second] <;> exact nz

theorem parabolicLap_add_potential (f g:ParabolicPotential) {z:ℂ} (nz:z≠0):parabolicLap (f.add g).eval z=parabolicLap f.eval z+parabolicLap g.eval z:=by
  rw [parabolicLap_potential (f.add g) nz,parabolicLap_potential f nz,parabolicLap_potential g nz]
  simp only [differentiate,ParabolicPotential.eval];ring

theorem parabolicLap_scale_potential (c:ℝ) (f:ParabolicPotential) {z:ℂ} (nz:z≠0):parabolicLap (scale c f).eval z=c*parabolicLap f.eval z:=by
  rw [parabolicLap_potential (scale c f) nz,parabolicLap_potential f nz]
  simp only [differentiate,ParabolicPotential.eval];ring

theorem parabolicLap_barrier (m η:ℝ) {z:ℂ} (nz:z≠0):
    parabolicLap (parabolicBarrier m η) z=(m^2-1)*z.re*parabolicRad (-m-3) z-
      η*(2*parabolicRad (-m-2) z+(m^2-4)*z.im^2*parabolicRad (-m-4) z):=by
  have e:parabolicLap (parabolicBarrier m η) z=parabolicLap (parabolicMono 1 0 (-2)) z+
      parabolicLap (parabolicMono 1 0 (-m-1)) z-η*parabolicLap (parabolicMono 0 2 (-m-2)) z:=by
    rw [←eval_barrier]
    change parabolicLap (barrier m η).eval z=parabolicLap (mono 1 0 (-2)).eval z+
      parabolicLap (mono 1 0 (-m-1)).eval z-η*parabolicLap (mono 0 2 (-m-2)).eval z
    rw [barrier,parabolicLap_add_potential _ _ nz,parabolicLap_add_potential _ _ nz,parabolicLap_scale_potential _ _ nz];ring
  rw [e,parabolicLap_xrad _ nz,parabolicLap_xrad _ nz,parabolicLap_yyrad _ nz,
    show -m-1-2= -m-3 by ring,show -m-2-2= -m-4 by ring]
  ring
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.parabolicLap_barrier
