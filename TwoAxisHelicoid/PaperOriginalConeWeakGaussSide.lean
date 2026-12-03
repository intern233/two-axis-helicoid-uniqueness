import TwoAxisHelicoid.PaperActualCentralInverseChart
import TwoAxisHelicoid.PaperStereoGaussConeSign

namespace TwoAxisHelicoid.Paper
open Complex Set Metric Filter Topology InnerProductSpace Laplacian Bornology
open scoped Topology ComplexConjugate Manifold
noncomputable section

/-- Transfer the physical normal cone on the original parameter through the
actual height inverse and back. No symmetry of a model Gauss map is assumed. -/
theorem original_height_cone_yields_weak_gauss_side {Y : ℂ→Fin 3→ℝ} {W : ℂ→ℂ}
    {n : ℂ→E3} {b d A B : ℝ} (direct upper : Bool)
    (mer : MeromorphicAt W 0) (order : meromorphicOrderAt W 0=(-1:ℤ))
    (height : ∀ᶠ z in 𝓝[≠] (0:ℂ),Y z 2=(W z).re+d)
    (reg : ∀ᶠ z in 𝓝[≠] (0:ℂ), (∀ i,HarmonicAt (fun w=>Y w i) z) ∧
      ConformalCoordinateDerivatives Y z ∧ Function.Injective (fderiv ℝ Y z))
    (actual : ∀ᶠ z in 𝓝[≠] (0:ℂ), ‖n z‖=1 ∧ stereoGauss (n z)=immersionGaussMap Y z)
    (Ap : 0≤A) (Bp : 0≤B)
    (line : ∀ᶠ z in 𝓝[≠] (0:ℂ),(W z-I*(b/2:ℝ)).im=0 → (n z) 2=0)
    (cone : ∀ᶠ z in 𝓝[≠] (0:ℂ),
      (if upper then 0<(W z-I*(b/2:ℝ)).im else (W z-I*(b/2:ℝ)).im<0) →
      (if direct then 0≤(n z) 2 else (n z) 2≤0) →
      centralHorizontalSquare Y z≤(A+B*|Y z 2|)^2) :
    ∃ M : ℝ, 0≤M ∧ ∀ᶠ z in 𝓝[≠] (0:ℂ),
      (if upper then 0<(W z-I*(b/2:ℝ)).im else (W z-I*(b/2:ℝ)).im<0) →
      -M ≤ (if direct then (-1:ℝ) else 1)*Real.log ‖immersionGaussMap Y z‖ := by
  let H:=fun z=>W z-I*(b/2:ℝ)
  obtain ⟨K,ht,kt,lh,good⟩:=genuine_exterior_normalized_height_chart mer order height reg b
  let X:=Y ∘ K
  have measured : ∀ᶠ w in cobounded ℂ, (∀ i,HarmonicAt (fun v=>X v i) w) ∧
      ConformalCoordinateDerivatives X w ∧ ((fun v=>X v 2)=ᶠ[𝓝 w] fun v=>v.re+d) ∧
      ((if upper then 0<w.im else w.im<0) → 0<Real.log ‖centralGaussSide direct X w‖ →
        centralHorizontalSquare X w≤(A+B*|X w 2|)^2) ∧
      (w.im=0 → Real.log ‖centralGaussSide direct X w‖≤0) := by
    filter_upwards [good,kt.eventually actual,kt.eventually line,kt.eventually cone] with w data geom ax bad
    obtain ⟨right,_,_,hc,cf,_,hi,geq,_,nz⟩:=data
    have sg : stereoGauss (n (K w))=immersionGaussMap X w := geom.2.trans geq.symm
    have nz' : stereoGauss (n (K w))≠0 := sg ▸ nz
    have sign:=stereo_log_height_hemisphere geom.1 nz'
    refine ⟨hc,cf,hi,?_,?_⟩
    · intro side pos
      apply bad
      · simpa only [right] using side
      · cases direct
        · exact sign.2.2 (by simpa [centralGaussSide,sg] using pos)
        · exact sign.2.1 (by simpa [centralGaussSide,sg] using pos)
    · intro real_
      have phys := ax (by rw [right];exact real_)
      have unit : ‖immersionGaussMap X w‖=1 := sg ▸ sign.1 phys
      cases direct <;> simp [centralGaussSide,unit]
  obtain ⟨R,_,far⟩:=hasBasis_cobounded_norm.mem_iff.mp measured
  obtain ⟨M,Mp,weak⟩:=actual_height_half_end_weak_sign_of_physical_cone (X:=X) (R:=R) (m₀:=0)
    direct upper Ap Bp (fun _ h=>(far h.le).1) (fun _ h=>(far h.le).2.1)
    (fun _ h=>(far h.le).2.2.1) (fun _ h=>(far h.le).2.2.2.1) (fun _ h=>(far h.le).2.2.2.2)
  refine ⟨M,Mp,?_⟩
  filter_upwards [ht.eventually weak,ht.eventually good,lh] with z bnd gg left
  intro side
  have actualG : immersionGaussMap X (H z)=immersionGaussMap Y z := by
    have eq:=gg.2.2.2.2.2.2.2.1
    exact eq.trans (congrArg (immersionGaussMap Y) left)
  exact actualG ▸ bnd side
end
end TwoAxisHelicoid.Paper
