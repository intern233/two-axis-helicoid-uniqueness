import TwoAxisHelicoid.PaperExplicitComplexMarking
import TwoAxisHelicoid.PaperHeightHodgeDifferential
import TwoAxisHelicoid.PaperPhi0Holomorphic

/-! The height differential of the same oriented marking is the literal
height form in the normal form. Normal equality is obtained from the
actual sphere-valued Gauss map, including its zeros and poles. -/

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Matrix
open scoped ContDiff Manifold RealInnerProductSpace
set_option maxHeartbeats 1600000
attribute [local irreducible] coordinateData

theorem model_vertical_root_literal : certifiedPeriodPair.weierstrassP (a0 : ℂ)=
    ((Real.pi/t0 : ℝ) : ℂ)-thetaZeta t0 1 := by
  have ht := certifiedClosedParameters.height_pos
  change (rhombicPeriodPair t0 ht).weierstrassP (a0:ℂ)=_
  have hl := thetaG_eq_weierstrassP_of_pos ht ht a0
    (real_not_mem_rhombic_lattice_of_pos ht certifiedClosedParameters.abscissa_mem.1
      (by linarith [certifiedClosedParameters.abscissa_mem.2]))
  have hG := certifiedClosedParameters.vertical_closed
  change thetaG t0 a0=0 at hG
  rw [hl] at hG
  rw [thetaZeta_one]
  linear_combination hG

theorem paperPhi0_height (z : ℂ) : paperPhi0 z 2=dh0 z := by
  unfold paperPhi0 coordinateData
  simp only [cons_val_two,head_cons,tail_cons,Complex.ofReal_one,mul_one]
  change I*(certifiedPeriodPair.weierstrassP z-certifiedPeriodPair.weierstrassP a0)=dh0 z
  rw [model_vertical_root_literal]
  rfl

/-- Two continuous unit normal fields with the same actual marked Gauss
map agree at every regular point, including both stereographic poles. -/
theorem marked_normals_unique {M : Set E3} (N N' : E3 → E3)
    (X : PuncturedPeriodTorus certifiedPeriodPair ≃ₜ M)
    (hN : ContinuousOn N M) (hN' : ContinuousOn N' M)
    (hU : ∀ x∈M,‖N x‖=1) (hU' : ∀ x∈M,‖N' x‖=1)
    (hG : ∀ z (hz : z∉certifiedPeriodPair.lattice),
      (z+a0∉certifiedPeriodPair.lattice → stereoGauss (N (X (torusPoint z hz)))=g1 z) ∧
      (z+a0∈certifiedPeriodPair.lattice → N (X (torusPoint z hz))=e3))
    (hG' : ∀ z (hz : z∉certifiedPeriodPair.lattice),
      (z+a0∉certifiedPeriodPair.lattice → stereoGauss (N' (X (torusPoint z hz)))=g1 z) ∧
      (z+a0∈certifiedPeriodPair.lattice → N' (X (torusPoint z hz))=e3))
    (z : ℂ) (hz : z∉certifiedPeriodPair.lattice) :
    N (X (torusPoint z hz))=N' (X (torusPoint z hz)) := by
  have h := (sphere_gauss_of_marking_coordinates N X hN hU hG z hz).trans
    (sphere_gauss_of_marking_coordinates N' X hN' hU' hG' z hz).symm
  exact congrArg Subtype.val (gaussSphereHomeomorph.symm.injective h)

theorem marked_model_height_pullback {κ : ℝ} (hκ : κ≠0)
    (N : E3 → E3)
    (X : PuncturedPeriodTorus certifiedPeriodPair ≃ₜ ((fun x : E3 => κ • x) '' paperM0))
    (hN : ContinuousOn N ((fun x : E3 => κ • x) '' paperM0))
    (hU : ∀ x∈((fun x : E3 => κ • x) '' paperM0),‖N x‖=1)
    (hX : ∀ q,(X q : E3)=κ • paperX0 q)
    (hG : ∀ z (hz : z∉certifiedPeriodPair.lattice),
      (z+a0∉certifiedPeriodPair.lattice → stereoGauss (N (X (torusPoint z hz)))=g1 z) ∧
      (z+a0∈certifiedPeriodPair.lattice → N (X (torusPoint z hz))=e3))
    (z : ℂ) (hz : z∉certifiedPeriodPair.lattice) (v : ℂ) :
    paperHeightDifferentialAmbient (N (X (torusPoint z hz)))
      (fderiv ℝ (fun w => κ • coordinateToEuclidean (X0global w)) z v)=
        (κ:ℂ)*dh0 z*v := by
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
  rw [hNN,hX,hcover z hz,hDf.fderiv,paperHeightDifferential_local D hn horth hlen hor]
  have hd := ((coordinateToEuclidean.hasFDerivAt.comp z (X0global_differential_all hz)).const_smul κ).fderiv
  have hDE := hDf.fderiv.symm.trans hd
  unfold paperLocalHeightDifferential
  rw [hDE]
  simp only [_root_.smul_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply,WithLp.ofLp_smul,ofLp_coord,Pi.smul_apply,smul_eq_mul,
    nullRealDerivative_apply,one_mul]
  change (((κ*(paperPhi0 z 2).re:ℝ):ℂ)-I*((κ*(I*paperPhi0 z 2).re:ℝ):ℂ))*v=_
  rw [paperPhi0_height]
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.model_vertical_root_literal
#print axioms TwoAxisHelicoid.Paper.marked_normals_unique
#print axioms TwoAxisHelicoid.Paper.marked_model_height_pullback
