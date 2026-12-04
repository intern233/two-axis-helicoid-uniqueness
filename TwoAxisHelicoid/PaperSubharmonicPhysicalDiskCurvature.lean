import TwoAxisHelicoid.PaperDiskJacobiLogSpeed
import TwoAxisHelicoid.PaperStatements
import TwoAxisHelicoid.Vendor.Plateau.Analysis.Elliptic.ComplexPlane.LaplacianCalculus

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Filter Topology Metric InnerProductSpace Laplacian Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian

/-- A subharmonic change of the logarithmic speed preserves nonpositive Gaussian curvature
for any genuine harmonic conformal immersed disk. -/
theorem subharmonically_weighted_physical_disk_curvature {r:ℝ} {X:ℂ→E3}
    (smooth:ContDiffOn ℝ ∞ X (cm1OpenDisk r)) (harm:∀ z∈cm1OpenDisk r,HarmonicAt X z)
    (iso:∀ z∈cm1OpenDisk r,⟪fderiv ℝ X z 1,fderiv ℝ X z I⟫=0 ∧ ‖fderiv ℝ X z 1‖=‖fderiv ℝ X z I‖)
    (reg:∀ z∈cm1OpenDisk r, Function.Injective (fderiv ℝ X z))
    (W:ℂ→ℝ) (sw:ContDiffOn ℝ ∞ W (cm1OpenDisk r))
    (lw:∀ z∈cm1OpenDisk r,0≤(Δ W) z)
    (g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) (cm1OpenDisk r))
    (coef:∀ (q:cm1OpenDisk r) (v w:ℂ),g.inner q v w=Real.exp (2*W q)*
      inner ℝ (fderiv ℝ X q v) (fderiv ℝ X q w)) (q:cm1OpenDisk r) :
    surfaceGaussianCurvature g q≤0 := by
  let D:=cm1OpenDisk r
  let v:=fun z:ℂ=>Real.log ‖fderiv ℝ X z 1‖
  let u:=v+W
  have ne (z:ℂ) (hz:z∈D):fderiv ℝ X z 1≠0 := fun zero=>one_ne_zero (reg z hz (zero.trans (map_zero _).symm))
  have av (z:ℂ) (hz:z∈D) : ContDiffAt ℝ ∞ v z := by
    have sx := smooth.contDiffAt (D.isOpen.mem_nhds hz)
    have dx : ContDiffAt ℝ ∞ (fun w=>fderiv ℝ X w 1) z :=
      (sx.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
    exact (dx.norm ℝ (ne z hz)).log (norm_ne_zero_iff.mpr (ne z hz))
  have au:ContDiffOn ℝ ∞ u D:=(fun z hz=>(av z hz).contDiffWithinAt.add (sw z hz))
  have form(p:D)(a b:ℂ):g.inner p a b=Real.exp (2*u p)*inner ℝ a b:=by
    rw [coef,conformal_linear_inner _ (iso p p.2).1 (iso p p.2).2]
    change _=Real.exp (2*(Real.log ‖fderiv ℝ X p 1‖+W p))*_
    rw [mul_add,Real.exp_add,two_mul (Real.log _),Real.exp_add,Real.exp_log (norm_pos_iff.mpr (ne p p.2))]
    ring
  have K:=cm1_conformal_openDisk_gaussian g au form q
  have u2:ContDiffAt ℝ 2 u q:=(au.contDiffAt (D.isOpen.mem_nhds q.2)).of_le (by simp)
  change surfaceGaussianCurvature g q*Real.exp (2*u q)= -(planePartial 1 (planePartial 1 u) q+planePartial I (planePartial I u) q) at K
  rw [←c2_plane_laplacian_columns u2] at K
  have speed:=harmonic_disk_jacobi_eq_log_speed_laplacian smooth harm iso reg q
  change jacobiPotentialDensity (surfaceCartesianEquiv ∘ X) q=2*(Δ v) q at speed
  have dot (w:Fin 3→ℝ) : 0≤w ⬝ᵥ w := Finset.sum_nonneg (fun i _=>mul_self_nonneg (w i))
  have posJ:0≤jacobiPotentialDensity (surfaceCartesianEquiv ∘ X) q:=add_nonneg (dot _) (dot _)
  have v2:ContDiffAt ℝ 2 v q:=(av q q.2).of_le (by simp)
  have w2:ContDiffAt ℝ 2 W q:=(sw.contDiffAt (D.isOpen.mem_nhds q.2)).of_le (by simp)
  have sum:(Δ u) q=(Δ v) q+(Δ W) q:=v2.laplacian_add w2
  apply nonpos_of_mul_nonpos_left _ (Real.exp_pos _ : 0 < Real.exp (2*u q))
  linarith only [K,sum,speed,posJ,lw q q.2]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.subharmonically_weighted_physical_disk_curvature
