import TwoAxisHelicoid.PaperDiskJacobiLogSpeed
import TwoAxisHelicoid.PaperStatements
import TwoAxisHelicoid.Vendor.Plateau.Analysis.Elliptic.ComplexPlane.LaplacianCalculus

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Filter Topology Metric InnerProductSpace Laplacian Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian

/-- Gaussian curvature of the physical first fundamental form divided by the
square of a positive linear height, computed in a regular conformal disk. -/
theorem harmonic_disk_height_rescaled_gaussian {r:ℝ} {X:ℂ→E3}
    (smooth:ContDiffOn ℝ ∞ X (cm1OpenDisk r)) (harm:∀ z∈cm1OpenDisk r,HarmonicAt X z)
    (iso:∀ z∈cm1OpenDisk r,⟪fderiv ℝ X z 1,fderiv ℝ X z I⟫=0 ∧ ‖fderiv ℝ X z 1‖=‖fderiv ℝ X z I‖)
    (reg:∀ z∈cm1OpenDisk r, Function.Injective (fderiv ℝ X z))
    (T:E3→L[ℝ]ℝ) (positive:∀ z∈cm1OpenDisk r,0<T (X z))
    (g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) (cm1OpenDisk r))
    (coef:∀ (q:cm1OpenDisk r) (v w:ℂ),g.inner q v w=((T (X q))^2)⁻¹*
      inner ℝ (fderiv ℝ X q v) (fderiv ℝ X q w)) (q:cm1OpenDisk r) :
    surfaceGaussianCurvature g q * (‖fderiv ℝ X q 1‖ / T (X q))^2 =
      -jacobiPotentialDensity (surfaceCartesianEquiv ∘ X) q/2 -
        ((fderiv ℝ (T ∘ X) q 1)^2 + (fderiv ℝ (T ∘ X) q I)^2)/(T (X q))^2 ∧
      surfaceGaussianCurvature g q≤0 := by
  let D:=cm1OpenDisk r
  let H:=T ∘ X
  let v:=fun z:ℂ=> Real.log ‖fderiv ℝ X z 1‖
  let u:=v - fun z=>Real.log (H z)
  have ne (z:ℂ) (hz:z∈D):fderiv ℝ X z 1≠0 := fun zero=>one_ne_zero (reg z hz (zero.trans (map_zero _).symm))
  have av (z:ℂ) (hz:z∈D) : ContDiffAt ℝ ∞ v z := by
    have sx := smooth.contDiffAt (D.isOpen.mem_nhds hz)
    have dx : ContDiffAt ℝ ∞ (fun w=>fderiv ℝ X w 1) z :=
      (sx.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
    exact (dx.norm ℝ (ne z hz)).log (norm_ne_zero_iff.mpr (ne z hz))
  have aH (z:ℂ) (hz:z∈D) : ContDiffAt ℝ ∞ H z := T.contDiff.contDiffAt.comp z (smooth.contDiffAt (D.isOpen.mem_nhds hz))
  have au : ContDiffOn ℝ ∞ u D := fun z hz=>((av z hz).sub ((aH z hz).log (positive z hz).ne')).contDiffWithinAt
  have exp (p:D) : Real.exp (2*u p)=(‖fderiv ℝ X p 1‖/H p)^2 := by
    change Real.exp (2*(Real.log ‖fderiv ℝ X p 1‖-Real.log (H p)))=_
    rw [two_mul, Real.exp_add, Real.exp_sub,Real.exp_log (norm_pos_iff.mpr (ne p p.property)),Real.exp_log (show 0<H p from positive p p.property),sq]
  have form (p:D) (a b:ℂ) : g.inner p a b=Real.exp (2*u p)*inner ℝ a b := by
    rw [exp,coef,conformal_linear_inner _ (iso p p.property).1 (iso p p.property).2]
    dsimp [H]
    ring
  have K := cm1_conformal_openDisk_gaussian g au form q
  have u2 := (au.contDiffAt (D.isOpen.mem_nhds q.property)).of_le (show (2:WithTop ℕ∞)≤∞ from by simp)
  have lap := c2_plane_laplacian_columns u2
  change surfaceGaussianCurvature g q*Real.exp (2*u q) = -(planePartial 1 (planePartial 1 u) q + planePartial I (planePartial I u) q) at K
  rw [←lap,exp] at K
  have v2 := (av q q.property).of_le (show (2:WithTop ℕ∞)≤∞ from by simp)
  have h2 := (aH q q.property).of_le (show (2:WithTop ℕ∞)≤∞ from by simp)
  have sub := v2.laplacian_sub (h2.log (positive q q.property).ne')
  have hh : HarmonicAt H (q:ℂ) := (harm q q.property).comp_CLM T
  have logH := DifferentialGeometry.Analysis.laplacian_log h2 (positive q q.property).ne'
  have harmonicZero : (Δ H) (q:ℂ)=(0:ℝ) := hh.2.self_of_nhds
  simp only [harmonicZero,zero_div,zero_sub] at logH
  have speed := harmonic_disk_jacobi_eq_log_speed_laplacian smooth harm iso reg q
  change jacobiPotentialDensity (surfaceCartesianEquiv ∘ X) q=2*(Δ v) q at speed
  change (Δ u) q=(Δ v) q - (Δ (fun z=>Real.log (H z))) q at sub
  have identity : surfaceGaussianCurvature g q*(‖fderiv ℝ X q 1‖/H q)^2 =
      -jacobiPotentialDensity (surfaceCartesianEquiv ∘ X) q/2-
        ((fderiv ℝ H q 1)^2+(fderiv ℝ H q I)^2)/(H q)^2 := by linarith only [K,sub,logH,speed]
  refine ⟨identity,?_⟩
  have dot (w:Fin 3→ℝ) : 0≤w ⬝ᵥ w := Finset.sum_nonneg (fun i _=>mul_self_nonneg (w i))
  have posJ : 0≤jacobiPotentialDensity (surfaceCartesianEquiv ∘ X) q := add_nonneg (dot _) (dot _)
  have factor : 0<(‖fderiv ℝ X q 1‖/H q)^2 := sq_pos_of_pos (div_pos (norm_pos_iff.mpr (ne q q.property)) (positive q q.property))
  apply nonpos_of_mul_nonpos_left _ factor
  apply identity.le.trans
  exact sub_nonpos.mpr ((div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr posJ) (by norm_num)).trans
    (div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)))

end TwoAxisHelicoid.Paper
