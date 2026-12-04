import TwoAxisHelicoid.PositiveHarmonicDiskGradient

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology

/-- A height oscillating by at most B on the parameter disk has
center gradient bounded by four times B divided by the radius. -/
theorem harmonic_height_gradient_from_oscillation {h:ℂ→ℝ}{r B:ℝ}(rp:0<r)(bp:0<B)
    (hh:HarmonicOnNhd h (ball 0 r))(bound:∀w∈ball (0:ℂ) r,|h w-h 0|≤B) (v:ℂ):
    ‖fderiv ℝ h 0 v‖≤(4*B/r)*‖v‖:=by
  let g(z:ℂ):=h z+(B-h 0)
  have gh:HarmonicOnNhd g (ball 0 r):=fun w hw=>(hh w hw).add (harmonicAt_const _)
  have val:g 0=B:=by dsimp only [g];ring
  have pos:∀z∈ball (0:ℂ) r,0≤g z:=by intro z hz;dsimp [g];linarith [(abs_le.mp (bound z hz)).1]
  have ht:=positive_harmonic_disk_gradient rp gh (val ▸ bp) pos v
  have eq:fderiv ℝ g 0=fderiv ℝ h 0:=by
    exact ((hh 0 (mem_ball_self rp)).1.differentiableAt (by simp) |>.hasFDerivAt.add_const (B-h 0)).fderiv
  simpa only [val,eq] using ht
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.harmonic_height_gradient_from_oscillation
