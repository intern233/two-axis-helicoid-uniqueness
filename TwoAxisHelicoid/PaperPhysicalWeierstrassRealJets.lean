import TwoAxisHelicoid.PaperStableDiskGaussCoordinates
import TwoAxisHelicoid.FiniteGaussDifferentialConvergence
import TwoAxisHelicoid.FiniteGaussDifferentialMetric
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Filter Metric Topology
open scoped Topology ContDiff

/-- Real Fréchet jets of a holomorphic vector on a disk obey the very
same Cauchy bounds as its complex derivatives in one variable. -/
theorem bounded_holomorphic_disk_real_jets {F:Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {f:ℂ→F} {r B:ℝ}
    (rp:0<r) (an:AnalyticOnNhd ℂ f (ball 0 r)) (bd:∀ z∈ball (0:ℂ) r,‖f z‖≤B)
    (n:ℕ) (z:ℂ) (hz:z∈closedBall 0 (r/2)) :
    ‖iteratedFDeriv ℝ n f z‖≤n.factorial*B/(r/4)^n := by
  have az:=an z (closedBall_subset_ball (half_lt_self rp) hz)
  have sc:= (show ContDiffAt ℂ n f z from az.contDiffAt).restrictScalars_iteratedFDeriv (𝕜:=ℝ)
  rw [←sc,Function.comp_apply,ContinuousMultilinearMap.norm_restrictScalars,norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact bounded_holomorphic_disk_has_uniform_interior_jets rp an bd n z hz

/-- If the actual first differential is a fixed real linear transform of
a holomorphic vector, Cauchy bounds all higher real jets of the immersion. -/
theorem actual_real_jet_bounds_of_bounded_holomorphic_differential
    {V W:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
    (L:W→L[ℝ](ℂ→L[ℝ]V)) {f:ℂ→V} {P:ℂ→W} {r B:ℝ} (rp:0<r)
    (an:AnalyticOnNhd ℂ P (ball 0 r)) (bd:∀ z∈ball (0:ℂ) r,‖P z‖≤B)
    (der:∀ z∈ball (0:ℂ) r,HasFDerivAt f (L (P z)) z)
    (n:ℕ) (z:ℂ) (hz:z∈closedBall 0 (r/2)) :
    ‖iteratedFDeriv ℝ (n+1) f z‖≤‖L‖*(n.factorial*B/(r/4)^n) := by
  have zi:=closedBall_subset_ball (half_lt_self rp) hz
  have eq:fderiv ℝ f=ᶠ[𝓝 z] L ∘ P:=by
    filter_upwards [isOpen_ball.mem_nhds zi] with w hw
    exact (der w hw).fderiv
  have sm:ContDiffAt ℝ n P z:=(show ContDiffAt ℂ n P z from (an z zi).contDiffAt).restrict_scalars ℝ
  rw [←norm_iteratedFDeriv_fderiv,(eq.iteratedFDeriv (𝕜:=ℝ) n).eq_of_nhds,L.iteratedFDeriv_comp_left sm (by simp)]
  exact (L.norm_compContinuousMultilinearMap_le _).trans (mul_le_mul_of_nonneg_left
    (bounded_holomorphic_disk_real_jets rp an bd n z hz) (norm_nonneg L))

def physicalNullCoefficient (a:ℝ):(Fin 3→ℂ)→L[ℝ](ℂ→L[ℝ]E3):=by
  let N:(Fin 3→ℂ)→L[ℝ](ℂ→L[ℝ](Fin 3→ℝ)):=
    {toFun:=nullRealDerivative,map_add':=by intro u v;ext w i;simp [mul_add],map_smul':=by
      intro c u;ext w i;simp [Complex.real_smul,mul_left_comm,mul_comm,mul_sub],cont:=continuous_nullRealDerivative}
  exact ((ContinuousLinearMap.compL ℝ ℂ (Fin 3→ℝ) E3) (a⁻¹ • coordinateToEuclidean)).comp N

theorem actual_physical_derivative_from_scaled_weierstrass_form {T:E3→L[ℝ]ℝ}
    (Y:PhysicalStableHeightDisk T) (p:cm1OpenDisk 1) {a:ℝ} (ap:0<a)
    {F:ℂ→cm1OpenDisk 1} {z:ℂ} {P:Fin 3→ℂ}
    (der:HasFDerivAt (fun v=>a • (Y.cartesian (F v)-Y.cartesian p)) (nullRealDerivative P) z) :
    HasFDerivAt (fun v=>Y.X (F v)) (physicalNullCoefficient a P) z := by
  let L: (Fin 3→ℝ)→L[ℝ]E3:=a⁻¹ • coordinateToEuclidean
  have base:HasFDerivAt (fun v=>L (a • (Y.cartesian (F v)-Y.cartesian p))+Y.X p)
      (L.comp (nullRealDerivative P)) z:=(L.hasFDerivAt.comp z der).add_const _
  have eq(v:ℂ):L (a • (Y.cartesian (F v)-Y.cartesian p))+Y.X p=Y.X (F v):=by
    change a⁻¹ • coordinateToEuclidean (a • (Y.cartesian (F v)-Y.cartesian p))+Y.X p=_
    rw [map_smul,inv_smul_smul₀ ap.ne',map_sub]
    change coordinateToEuclidean (surfaceCartesianEquiv (Y.X (F v)))-coordinateToEuclidean (surfaceCartesianEquiv (Y.X p))+Y.X p=_
    rw [surfaceEuclidean_toCartesian,surfaceEuclidean_toCartesian,sub_add_cancel]
  exact (funext eq) ▸ base

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.actual_real_jet_bounds_of_bounded_holomorphic_differential
#print axioms TwoAxisHelicoid.Paper.actual_physical_derivative_from_scaled_weierstrass_form
