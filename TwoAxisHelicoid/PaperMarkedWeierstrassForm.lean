import TwoAxisHelicoid.PaperMarkedHeightDifferential

/-! All three components of the genuine ambient coordinate-plus-Hodge
form, pulled back by the same normal and the same scaled model marking. -/

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Matrix
open scoped RealInnerProductSpace
set_option maxHeartbeats 1600000

def paperCoordinateHodgeForm (n v : E3) (j : Fin 3) : ℂ :=
  (v j : ℂ)-I*((cross3 n v) j : ℂ)

theorem marked_model_weierstrass_pullback {κ : ℝ} (hκ : κ≠0)
    (N : E3 → E3)
    (X : PuncturedPeriodTorus certifiedPeriodPair ≃ₜ ((fun x : E3 => κ • x) '' paperM0))
    (hN : ContinuousOn N ((fun x : E3 => κ • x) '' paperM0))
    (hU : ∀ x∈((fun x : E3 => κ • x) '' paperM0),‖N x‖=1)
    (hX : ∀ q,(X q : E3)=κ • paperX0 q)
    (hG : ∀ z (hz : z∉certifiedPeriodPair.lattice),
      (z+a0∉certifiedPeriodPair.lattice → stereoGauss (N (X (torusPoint z hz)))=g1 z) ∧
      (z+a0∈certifiedPeriodPair.lattice → N (X (torusPoint z hz))=e3))
    (z : ℂ) (hz : z∉certifiedPeriodPair.lattice) (v : ℂ) (j : Fin 3) :
    paperCoordinateHodgeForm (N (X (torusPoint z hz)))
      (fderiv ℝ (fun w => κ • coordinateToEuclidean (X0global w)) z v) j=
        (κ:ℂ)*paperPhi0 z j*v := by
  obtain ⟨N',hN',hU',_,_,hcover,hD,_,hG',_⟩ := model_marking_for κ hκ
  dsimp only at hcover hD hG'
  have hGX' : ∀ w (hw : w∉certifiedPeriodPair.lattice),
      (w+a0∉certifiedPeriodPair.lattice → stereoGauss (N' (X (torusPoint w hw)))=g1 w) ∧
      (w+a0∈certifiedPeriodPair.lattice → N' (X (torusPoint w hw))=e3) := by
    intro w hw
    rw [hX,hcover w hw]
    exact hG' w hw
  have hNN := marked_normals_unique N N' X hN hN' hU hU' hG hGX' z hz
  obtain ⟨D,hDf,_,horth,hlen,hor⟩ := hD z hz
  have hn : ‖N' (κ • coordinateToEuclidean (X0global z))‖=1 := by
    rw [← hcover z hz]
    exact hU' _ ⟨paperX0 (torusPoint z hz),mem_range_self _,rfl⟩
  rw [hNN,hX,hcover z hz,hDf.fderiv]
  unfold paperCoordinateHodgeForm
  rw [oriented_conformal_tangent_complex D hn horth hlen hor]
  have hd := ((coordinateToEuclidean.hasFDerivAt.comp z (X0global_differential_all hz)).const_smul κ).fderiv
  have hDE := hDf.fderiv.symm.trans hd
  rw [hDE]
  simp only [_root_.smul_apply,ContinuousLinearMap.comp_apply,
    WithLp.ofLp_smul,ofLp_coord,Pi.smul_apply,smul_eq_mul,nullRealDerivative_apply]
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> ring

theorem marked_model_weierstrass_displayed {κ : ℝ} (hκ : κ≠0)
    (N : E3 → E3)
    (X : PuncturedPeriodTorus certifiedPeriodPair ≃ₜ ((fun x : E3 => κ • x) '' paperM0))
    (hN : ContinuousOn N ((fun x : E3 => κ • x) '' paperM0))
    (hU : ∀ x∈((fun x : E3 => κ • x) '' paperM0),‖N x‖=1)
    (hX : ∀ q,(X q : E3)=κ • paperX0 q)
    (hG : ∀ z (hz : z∉certifiedPeriodPair.lattice),
      (z+a0∉certifiedPeriodPair.lattice → stereoGauss (N (X (torusPoint z hz)))=g1 z) ∧
      (z+a0∈certifiedPeriodPair.lattice → N (X (torusPoint z hz))=e3))
    (z : ℂ) (hz : z∉certifiedPeriodPair.lattice)
    (hm : z-a0∉certifiedPeriodPair.lattice) (hp : z+a0∉certifiedPeriodPair.lattice)
    (v : ℂ) (j : Fin 3) :
    paperCoordinateHodgeForm (N (X (torusPoint z hz)))
      (fderiv ℝ (fun w => κ • coordinateToEuclidean (X0global w)) z v) j=
        (κ:ℂ)*Phi0 z j*v := by
  rw [marked_model_weierstrass_pullback hκ N X hN hU hX hG z hz,
    paperPhi0_eq_displayed hz hm hp]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.marked_model_weierstrass_pullback
#print axioms TwoAxisHelicoid.Paper.marked_model_weierstrass_displayed
