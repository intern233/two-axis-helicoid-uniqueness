import TwoAxisHelicoid.PaperRescaledCompanionEuclideanSpeed
import Mathlib.Analysis.Normed.Module.FiniteDimension
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Function Metric Asymptotics
open scoped Topology
/-- At an immersed chart center, equality of the two differential speeds yields an
arbitrarily sharp comparison of actual centered chords. No derivatives of a path
through the center, nor any regularity of the second derivative, enter the estimate. -/
theorem equal_differential_speeds_bound_centered_chords
    {X Y:ℂ→E3}{z:ℂ}{A B:ℂ→L[ℝ]E3}(dx:HasFDerivAt X A z)(dy:HasFDerivAt Y B z)
    (inj:Injective A)(speed:∀v,‖B v‖≤‖A v‖){C:ℝ}(hc:1<C):
    ∀ᶠ w in 𝓝 z,dist (Y w) (Y z)≤C*dist (X w) (X z):=by
  obtain ⟨K,kp,low⟩:=A.toLinearMap.injective_iff_antilipschitz.mp inj
  have kr:0<(K:ℝ):=by exact_mod_cast kp
  let η:=(C-1)/(C+1)
  have cp:0<C+1:=by linarith
  have ep:0<η:=div_pos (sub_pos.mpr hc) cp
  have id:1+η=C*(1-η):=by dsimp [η];field_simp;ring
  have lower(v:ℂ):‖v‖≤(K:ℝ)*‖A v‖:=by
    simpa only [map_zero,dist_zero_right,ContinuousLinearMap.coe_coe] using low.le_mul_dist v 0
  filter_upwards [dx.isLittleO.bound (div_pos ep kr),dy.isLittleO.bound (div_pos ep kr)] with w ex ey
  let v:=w-z
  have small:(η/(K:ℝ))*‖v‖≤η*‖A v‖:=by
    calc (η/(K:ℝ))*‖v‖≤(η/(K:ℝ))*((K:ℝ)*‖A v‖):=mul_le_mul_of_nonneg_left (lower v) (div_nonneg ep.le kr.le)
      _=η*‖A v‖:=by field_simp
  have x:‖X w-X z-A v‖≤η*‖A v‖:=ex.trans small
  have y:‖Y w-Y z-B v‖≤η*‖A v‖:=ey.trans small
  have ux: (1-η)*‖A v‖≤‖X w-X z‖:=by
    have h:=norm_sub_norm_le (A v) (X w-X z)
    rw [norm_sub_rev (A v) (X w-X z)] at h;linarith
  have uy:‖Y w-Y z‖≤(1+η)*‖A v‖:=by linarith [norm_sub_norm_le (Y w-Y z) (B v),speed v]
  rw [dist_eq_norm,dist_eq_norm]
  exact uy.trans (by rw [id,mul_assoc];exact mul_le_mul_of_nonneg_left ux (zero_le_one.trans hc.le))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.equal_differential_speeds_bound_centered_chords
