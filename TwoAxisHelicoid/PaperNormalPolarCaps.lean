import TwoAxisHelicoid.PaperStereographicGauss

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology
open scoped Topology

/-- Large absolute log of stereographic radius places the actual unit normal
in either of two prescribed polar caps, however small. -/
theorem large_log_gauss_in_polar_caps {ν : ℝ} (v : ν<1) :
    ∃ T : ℝ, ∀ N : E3, ‖N‖=1 → stereoGauss N≠0 →
      T≤|Real.log ‖stereoGauss N‖| → ν≤|N 2| := by
  let A := max 2 ((1+ν)/(1-ν))
  have ap : 0<A := (by norm_num : (0:ℝ)<2).trans_le (le_max_left _ _)
  have positive (x : ℝ) (big : A≤x) : ν≤(x^2-1)/(1+x^2) := by
    have x1 : 1≤x := (by norm_num : (1:ℝ)≤2).trans ((le_max_left _ _).trans big)
    have x2 : x≤x^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr x1) (zero_le_one.trans x1)]
    have h := (div_le_iff₀ (sub_pos.mpr v)).mp ((le_max_right (2:ℝ) ((1+ν)/(1-ν))).trans (big.trans x2))
    exact (le_div_iff₀ (by positivity)).mpr (by linarith)
  use Real.log A
  intro N hn nz large
  let x := ‖stereoGauss N‖
  have xp : 0<x := norm_pos_iff.mpr nz
  have np : N≠e3 := by intro e; apply nz; simp [e,stereoGauss,e3]
  have eqN := congrArg (fun p:E3 => p 2) (inverseStereoGauss_stereoGauss hn np)
  change (x^2+1)⁻¹*(x^2-1) = N 2 at eqN
  have N2 : (x^2-1)/(1+x^2)=N 2 := by simpa only [div_eq_mul_inv,add_comm, mul_comm] using eqN
  change Real.log A≤|Real.log x| at large
  by_cases pos : 0≤Real.log x
  · have big := (Real.log_le_log_iff ap xp).mp ((abs_of_nonneg pos) ▸ large)
    exact ((positive x big).trans_eq N2).trans (le_abs_self _)
  · rw [abs_of_nonpos (le_of_not_ge pos),←Real.log_inv] at large
    have big := (Real.log_le_log_iff ap (inv_pos.mpr xp)).mp large
    have e : (x⁻¹^2-1)/(1+x⁻¹^2) = -((x^2-1)/(1+x^2)) := by
      field_simp [xp.ne']
      ring
    have h := positive x⁻¹ big
    rw [e,N2] at h
    exact h.trans (neg_le_abs _)

end TwoAxisHelicoid.Paper
