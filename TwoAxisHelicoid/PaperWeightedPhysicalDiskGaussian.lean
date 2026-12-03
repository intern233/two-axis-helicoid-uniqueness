import TwoAxisHelicoid.PaperHalfspaceDiskCurvature

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Filter Topology Metric InnerProductSpace Laplacian Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian

/-- Pointwise Gaussian curvature for an arbitrary smooth conformal weight on a genuine minimal disk. The Jacobi density and Euclidean speed are those of the unweighted immersion. -/
theorem harmonic_disk_weighted_gaussian_identity {r:ℝ} {X:ℂ→E3}
    (smooth:ContDiffOn ℝ ∞ X (cm1OpenDisk r)) (harm:∀ z∈cm1OpenDisk r,HarmonicAt X z)
    (iso:∀ z∈cm1OpenDisk r,⟪fderiv ℝ X z 1,fderiv ℝ X z I⟫=0 ∧ ‖fderiv ℝ X z 1‖=‖fderiv ℝ X z I‖)
    (reg:∀ z∈cm1OpenDisk r,Function.Injective (fderiv ℝ X z))
    (f:ℂ→ℝ) (sf:ContDiffOn ℝ ∞ f (cm1OpenDisk r)) (g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) (cm1OpenDisk r))
    (coef:∀ (q:cm1OpenDisk r) (v w:ℂ),g.inner q v w=Real.exp (2*f q)*inner ℝ (fderiv ℝ X q v) (fderiv ℝ X q w))
    (q:cm1OpenDisk r) :
    surfaceGaussianCurvature g q * (Real.exp (2*f q)*‖fderiv ℝ X q 1‖^2) =
      -jacobiPotentialDensity (surfaceCartesianEquiv ∘ X) q/2 - (Δ f) q := by
  let D:=cm1OpenDisk r
  let v:=fun z:ℂ=>Real.log ‖fderiv ℝ X z 1‖
  let u:=f+v
  have ne (z:ℂ) (hz:z∈D):fderiv ℝ X z 1≠0:=fun zero=>one_ne_zero (reg z hz (zero.trans (map_zero _).symm))
  have av (z:ℂ) (hz:z∈D):ContDiffAt ℝ ∞ v z:=by
    have sx:=smooth.contDiffAt (D.isOpen.mem_nhds hz)
    have dx:ContDiffAt ℝ ∞ (fun w=>fderiv ℝ X w 1) z:=(sx.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
    exact (dx.norm ℝ (ne z hz)).log (norm_ne_zero_iff.mpr (ne z hz))
  have au:ContDiffOn ℝ ∞ u D:=sf.add fun z hz=>(av z hz).contDiffWithinAt
  have exp (p:D):Real.exp (2*u p)=Real.exp (2*f p)*‖fderiv ℝ X p 1‖^2:=by
    change Real.exp (2*(f p+Real.log ‖fderiv ℝ X p 1‖))=_
    rw [mul_add,Real.exp_add,two_mul (Real.log _),Real.exp_add,Real.exp_log (norm_pos_iff.mpr (ne p p.property)),sq]
  have form (p:D) (a b:ℂ):g.inner p a b=Real.exp (2*u p)*inner ℝ a b:=by
    rw [exp,coef,conformal_linear_inner _ (iso p p.property).1 (iso p p.property).2]
    ring
  have K:=cm1_conformal_openDisk_gaussian g au form q
  have uq:=(au.contDiffAt (D.isOpen.mem_nhds q.property)).of_le (show (2:WithTop ℕ∞)≤∞ from by simp)
  change surfaceGaussianCurvature g q*Real.exp (2*u q) = -(planePartial 1 (planePartial 1 u) q + planePartial I (planePartial I u) q) at K
  rw [←c2_plane_laplacian_columns uq,exp] at K
  have fq:=(sf.contDiffAt (D.isOpen.mem_nhds q.property)).of_le (show (2:WithTop ℕ∞)≤∞ from by simp)
  have vq:=(av q q.property).of_le (show (2:WithTop ℕ∞)≤∞ from by simp)
  have add: (Δ u) q=(Δ f) q+(Δ v) q:=fq.laplacian_add vq
  have sp:=harmonic_disk_jacobi_eq_log_speed_laplacian smooth harm iso reg q
  change jacobiPotentialDensity (surfaceCartesianEquiv ∘ X) q=2*(Δ v) q at sp
  linarith only [K,add,sp]

end TwoAxisHelicoid.Paper
