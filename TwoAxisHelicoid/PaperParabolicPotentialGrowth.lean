import TwoAxisHelicoid.PaperParabolicMonomialJets
noncomputable section
namespace TwoAxisHelicoid.Paper.ParabolicPotential
open Set Function Filter Topology Complex

theorem polynomial_growth (e:ParabolicPotential):∃C:ℝ,0<C ∧ ∃N:ℕ,∀z:ℂ,1≤‖z‖→|e.eval z|≤C*‖z‖^N:=by
  induction e with
  | mono i j p=>
    obtain ⟨n,pn⟩:=exists_nat_gt p
    refine ⟨1,zero_lt_one,i+j+n,?_⟩
    intro z hz
    have po:|parabolicRad p z|≤‖z‖^n:=by
      rw [parabolicRad_norm,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),←Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hz pn.le
    change |z.re^i*z.im^j*parabolicRad p z|≤_
    rw [abs_mul,abs_mul,abs_pow,abs_pow,one_mul,pow_add,pow_add]
    gcongr
    · exact Complex.abs_re_le_norm z
    · exact Complex.abs_im_le_norm z
  | add f g fc gc=>
    obtain ⟨a,ap,i,fa⟩:=fc
    obtain ⟨b,bp,j,gb⟩:=gc
    refine ⟨a+b,add_pos ap bp,i+j,?_⟩
    intro z hz
    have fj:‖z‖^i≤‖z‖^(i+j):=pow_le_pow_right₀ hz (Nat.le_add_right ..)
    have gj:‖z‖^j≤‖z‖^(i+j):=pow_le_pow_right₀ hz (Nat.le_add_left ..)
    calc |f.eval z+g.eval z|≤|f.eval z|+|g.eval z|:=abs_add_le .. 
         _≤a*‖z‖^(i+j)+b*‖z‖^(i+j):=add_le_add ((fa z hz).trans (mul_le_mul_of_nonneg_left fj ap.le))
            ((gb z hz).trans (mul_le_mul_of_nonneg_left gj bp.le))
         _=(a+b)*‖z‖^(i+j):=by ring
  | scale c f ih=>
    obtain ⟨a,ap,i,fa⟩:=ih
    refine ⟨(|c|+1)*a,mul_pos (by positivity) ap,i,?_⟩
    intro z hz
    change |c*f.eval z|≤_
    rw [abs_mul,mul_assoc]
    exact mul_le_mul (by linarith : |c|≤|c|+1) (fa z hz) (abs_nonneg _) (by positivity)
end TwoAxisHelicoid.Paper.ParabolicPotential
#print axioms TwoAxisHelicoid.Paper.ParabolicPotential.polynomial_growth
