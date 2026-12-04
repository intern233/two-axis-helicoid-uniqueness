import TwoAxisHelicoid.PaperSpinMorseSaddleBlockWeight

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Complex Metric Manifold
open scoped Manifold ContDiff
local notation "Rp" => 𝓘(ℝ,ℂ)

def spinPlanarMorseHeight (z : ℂ) : ℝ := z.re^2+z.im^4-z.im^2

theorem spinPlanarMorseHeight_smooth : ContDiff ℝ ∞ spinPlanarMorseHeight :=
  ((Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 4)).sub (Complex.imCLM.contDiff.pow 2)

def spinPlanarOuterScale (k y : ℝ) : ℝ := Real.sqrt (y^2+(k-1))
def spinPlanarOuterWrite (k : ℝ) (z : ℂ) : ℂ := ⟨spinPlanarOuterScale k z.im*z.re,z.im⟩
def spinPlanarOuterRead (k : ℝ) (z : ℂ) : ℂ := ⟨z.re/spinPlanarOuterScale k z.im,z.im⟩

theorem spinPlanarOuterScale_positive {k : ℝ} (hk : 1<k) (y : ℝ) : 0<spinPlanarOuterScale k y :=
  Real.sqrt_pos.mpr (by linarith [sq_nonneg y])

theorem spinPlanarOuterScale_sq {k : ℝ} (hk : 1<k) (y : ℝ) : spinPlanarOuterScale k y ^2=y^2+(k-1) :=
  Real.sq_sqrt (by linarith [sq_nonneg y])

theorem spinPlanarOuterScale_smooth {k : ℝ} (hk : 1<k) : ContDiff ℝ ∞ (spinPlanarOuterScale k) :=
  ((contDiff_id.pow 2).add contDiff_const).sqrt (fun y=>ne_of_gt (by change 0<y^2+(k-1); linarith [sq_nonneg y]))

def spinPlanarOuterDif {k : ℝ} (hk : 1<k) : ℂ ≃ₘ^∞⟮Rp,Rp⟯ ℂ where
  toFun := spinPlanarOuterWrite k
  invFun := spinPlanarOuterRead k
  left_inv z := by
    apply Complex.ext
    · change spinPlanarOuterScale k z.im*z.re/spinPlanarOuterScale k z.im=z.re
      field_simp [(spinPlanarOuterScale_positive hk z.im).ne']
    · rfl
  right_inv z := by
    apply Complex.ext
    · change spinPlanarOuterScale k z.im*(z.re/spinPlanarOuterScale k z.im)=z.re
      field_simp [(spinPlanarOuterScale_positive hk z.im).ne']
    · rfl
  contMDiff_toFun := by
    apply ContDiff.contMDiff
    change ContDiff ℝ ∞ (Complex.equivRealProdCLM.symm ∘ fun z : ℂ=>(spinPlanarOuterScale k z.im*z.re,z.im))
    exact Complex.equivRealProdCLM.symm.contDiff.comp ((((spinPlanarOuterScale_smooth hk).comp Complex.imCLM.contDiff).mul Complex.reCLM.contDiff).prodMk Complex.imCLM.contDiff)
  contMDiff_invFun := by
    apply ContDiff.contMDiff
    change ContDiff ℝ ∞ (Complex.equivRealProdCLM.symm ∘ fun z : ℂ=>(z.re/spinPlanarOuterScale k z.im,z.im))
    exact Complex.equivRealProdCLM.symm.contDiff.comp ((Complex.reCLM.contDiff.div ((spinPlanarOuterScale_smooth hk).comp Complex.imCLM.contDiff)
      (fun z=>(spinPlanarOuterScale_positive hk z.im).ne')).prodMk Complex.imCLM.contDiff)

theorem spinPlanarOuter_height {k : ℝ} (hk : 1<k) (z : ℂ) :
    spinPlanarMorseHeight (spinPlanarOuterDif hk z)-k*(k-1) = (z.im^2+k-1)*(‖z‖^2-k) := by
  change (spinPlanarOuterScale k z.im*z.re)^2+z.im^4-z.im^2-k*(k-1)=_
  rw [mul_pow,spinPlanarOuterScale_sq hk,Complex.sq_norm,Complex.normSq_apply]
  ring

theorem spinPlanarOuter_disk {k : ℝ} (hk : 1<k) : spinPlanarOuterDif hk '' closedBall 0 (Real.sqrt k) =
    {z | spinPlanarMorseHeight z≤k*(k-1)} := by
  ext z
  let x := (spinPlanarOuterDif hk).symm z
  have hx : spinPlanarOuterDif hk x=z := (spinPlanarOuterDif hk).apply_symm_apply _
  have pos : 0<x.im^2+k-1 := by linarith [sq_nonneg x.im]
  have eq := spinPlanarOuter_height hk x
  rw [hx] at eq
  have hs := Real.sq_sqrt (show 0≤k by linarith)
  have iff' : ‖x‖≤Real.sqrt k ↔ spinPlanarMorseHeight z≤k*(k-1) := by
    rw [←sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg k),hs]
    exact ⟨fun h=>by nlinarith [mul_nonpos_of_nonneg_of_nonpos pos.le (sub_nonpos.mpr h)],
      fun h=>by by_contra! hbad; nlinarith [mul_pos pos (sub_pos.mpr hbad)]⟩
  constructor
  · rintro ⟨v,hv,hz⟩
    have vx : v=x := (spinPlanarOuterDif hk).injective (hz.trans hx.symm)
    exact iff'.mp (by simpa only [←vx,mem_closedBall,dist_zero_right] using hv)
  · intro h;exact ⟨x,by simpa only [mem_closedBall,dist_zero_right] using iff'.mpr h,hx⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinPlanarOuter_disk
