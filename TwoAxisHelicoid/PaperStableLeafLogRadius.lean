import TwoAxisHelicoid.PaperCKMRArbitraryConformalChart
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology InnerProductSpace Laplacian

/-- The radial Laplacian numerator for a harmonic conformal map into
three-space. The two conformal derivatives can vanish. -/
theorem spatial_log_radius_numerator_nonnegative
    (x y z a b c d e f : ℝ) (eq : a^2+b^2+c^2=d^2+e^2+f^2)
    (orth : a*d+b*e+c*f=0) :
    0≤(x^2+y^2+z^2)*(a^2+b^2+c^2)-
      ((x*a+y*b+z*c)^2 + (x*d+y*e+z*f)^2) := by
  let L := a^2+b^2+c^2
  let J := x*(b*f-c*e)+y*(c*d-a*f)+z*(a*e-b*d)
  have gram : J^2 =
      (x^2+y^2+z^2)*((a^2+b^2+c^2)*(d^2+e^2+f^2)-(a*d+b*e+c*f)^2)-
      (d^2+e^2+f^2)*(x*a+y*b+z*c)^2-(a^2+b^2+c^2)*(x*d+y*e+z*f)^2+
      2*(a*d+b*e+c*f)*(x*a+y*b+z*c)*(x*d+y*e+z*f) := by dsimp [J];ring
  rw [orth,←eq] at gram
  by_cases lp : 0<L
  · apply nonneg_of_mul_nonneg_right _ lp
    calc
      0≤J^2 := sq_nonneg _
      _ = _ := by rw [gram];dsimp [L];ring
  · have nL : a^2+b^2+c^2≤0 := le_of_not_gt lp
    have zero3 (i j k:ℝ) (bound:i^2+j^2+k^2≤0) : i=0 ∧ j=0 ∧ k=0 := by
      have zi : i^2=0 := le_antisymm (by linarith only [bound,sq_nonneg j,sq_nonneg k]) (sq_nonneg _)
      have zj : j^2=0 := le_antisymm (by linarith only [bound,sq_nonneg i,sq_nonneg k]) (sq_nonneg _)
      have zk : k^2=0 := le_antisymm (by linarith only [bound,sq_nonneg i,sq_nonneg j]) (sq_nonneg _)
      exact ⟨sq_eq_zero_iff.mp zi,sq_eq_zero_iff.mp zj,sq_eq_zero_iff.mp zk⟩
    obtain ⟨na,nb,nc⟩ := zero3 a b c nL
    obtain ⟨nd,ne,nf⟩ := zero3 d e f (eq ▸ nL)
    simp [na,nb,nc,nd,ne,nf]

/-- In a conformal harmonic chart the logarithm of squared Euclidean
distance to the origin is subharmonic at every point away from the origin.
This is the local radial term in the punctured stable-leaf metric. -/
theorem harmonic_conformal_log_spatial_radius_subharmonic
    {x y h:ℂ→ℝ} {z:ℂ} (hx:HarmonicAt x z) (hy:HarmonicAt y z) (hh:HarmonicAt h z)
    (iso : (planePartial 1 x z)^2+(planePartial 1 y z)^2+(planePartial 1 h z)^2 =
      (planePartial I x z)^2+(planePartial I y z)^2+(planePartial I h z)^2)
    (orth : planePartial 1 x z*planePartial I x z+planePartial 1 y z*planePartial I y z+
      planePartial 1 h z*planePartial I h z=0)
    (away : 0<x z*x z+y z*y z+h z*h z) :
    let d := fun w => x w*x w+y w*y w+h w*h w
    AnalyticAt ℝ (fun w=>Real.log (d w)) z ∧ 0≤(Δ (fun w=>Real.log (d w))) z := by
  let d := fun w => x w*x w+y w*y w+h w*h w
  have dp : 0<d z := away
  have ax := _root_.HarmonicAt.analyticAt hx
  have ay := _root_.HarmonicAt.analyticAt hy
  have ah := _root_.HarmonicAt.analyticAt hh
  have xx : AnalyticAt ℝ (fun w=>x w*x w) z := ax.mul ax
  have yy : AnalyticAt ℝ (fun w=>y w*y w) z := ay.mul ay
  have ss : AnalyticAt ℝ (fun w => h w*h w) z := ah.mul ah
  have dA : AnalyticAt ℝ d z := (xx.add yy).add ss
  refine ⟨(analyticAt_log dp).comp dA,?_⟩
  have line (v:ℂ) : planePartial v d z =
      2*(x z*planePartial v x z+y z*planePartial v y z+h z*planePartial v h z) := by
    change planePartial v (fun w=>x w*x w+y w*y w+h w*h w) z=_
    have sumA : AnalyticAt ℝ (fun w=>x w*x w+y w*y w) z := xx.add yy
    rw [planePartial_add sumA.differentiableAt ss.differentiableAt,
      planePartial_add xx.differentiableAt yy.differentiableAt,planePartial_mul ax.differentiableAt ax.differentiableAt,
      planePartial_mul ay.differentiableAt ay.differentiableAt,planePartial_mul ah.differentiableAt ah.differentiableAt]
    ring
  have lap : (Δ d) z=4*((planePartial 1 x z)^2+(planePartial 1 y z)^2+(planePartial 1 h z)^2) := by
    change (Δ (((fun w=>x w*x w)+(fun w=>y w*y w))+(fun w=>h w*h w))) z=_
    rw [(xx.add yy).contDiffAt.laplacian_add ss.contDiffAt,xx.contDiffAt.laplacian_add yy.contDiffAt,
      laplacian_mul_plane ax ax,laplacian_mul_plane ay ay,laplacian_mul_plane ah ah,
      hx.2.self_of_nhds,hy.2.self_of_nhds,hh.2.self_of_nhds]
    simp only [Pi.zero_apply,mul_zero,zero_add]
    nlinarith only [iso]
  change 0≤(Δ (fun w=>Real.log (d w))) z
  rw [plane_laplacian_real_log dA dp,line,line,lap]
  apply div_nonneg _ (sq_nonneg _)
  dsimp only [d]
  nlinarith only [spatial_log_radius_numerator_nonnegative (x z) (y z) (h z) _ _ _ _ _ _ iso orth]

end TwoAxisHelicoid.Paper
