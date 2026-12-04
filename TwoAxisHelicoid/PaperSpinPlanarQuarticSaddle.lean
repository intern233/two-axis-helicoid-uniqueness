import TwoAxisHelicoid.PaperSpinPlanarThreeBoundaryDisks
import TwoAxisHelicoid.PaperSpinActualMorseSaddleBlock

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Complex Metric Manifold
open scoped Manifold ContDiff
local notation "Rp" => 𝓘(ℝ,ℂ)

theorem spinPlanarMorse_band_compact :
    IsCompact (spinPlanarMorseHeight ⁻¹' Icc (0-1/8) (0+1/8)) := by
  have hk:(1:ℝ)<2:=by norm_num
  have H: IsCompact {z:ℂ | spinPlanarMorseHeight z≤(2:ℝ)*(2-1)}:=
    spinPlanarOuter_disk hk ▸ (isCompact_closedBall (0:ℂ) (Real.sqrt 2)).image (spinPlanarOuterDif hk).continuous
  exact H.of_isClosed_subset (isClosed_Icc.preimage spinPlanarMorseHeight_smooth.continuous) (fun z hz=>hz.2.trans (by norm_num))

theorem spinPlanarMorse_band_regular (z : ℂ) (hz:spinPlanarMorseHeight z∈Icc (0-1/8) (0+1/8)) (nz:z≠0) : spinSurfaceRegularAt spinPlanarMorseHeight z := by
  refine ⟨z,by trivial,?_⟩
  change fderiv ℝ spinPlanarMorseHeight z≠0
  intro zero
  have d:HasFDerivAt spinPlanarMorseHeight (0:ℂ→L[ℝ]ℝ) z:=zero ▸ (spinPlanarMorseHeight_smooth.differentiable (by simp) z).hasFDerivAt
  have dx:HasDerivAt (fun s:ℝ=>spinPlanarMorseHeight (z+(s:ℂ))) 0 0:=by
    have df:HasDerivAt (fun s:ℝ=>z+(s:ℂ)) 1 0:=Complex.ofRealCLM.hasDerivAt.const_add z
    have p:z+((0:ℝ):ℂ)=z:=by simp
    have dz:HasFDerivAt spinPlanarMorseHeight (0:ℂ→L[ℝ]ℝ) (z+((0:ℝ):ℂ)):=by rwa [p]
    exact dz.comp_hasDerivAt 0 df
  have dy:HasDerivAt (fun s:ℝ=>spinPlanarMorseHeight (z+(s:ℂ)*I)) 0 0:=by
    have df:HasDerivAt (fun s:ℝ=>z+(s:ℂ)*I) I 0:=by
      have h:HasDerivAt (fun s:ℝ=>(s:ℂ)) 1 0:=Complex.ofRealCLM.hasDerivAt
      simpa only [one_mul] using (h.mul_const I).const_add z
    have p:z+((0:ℝ):ℂ)*I=z:=by simp
    have dz:HasFDerivAt spinPlanarMorseHeight (0:ℂ→L[ℝ]ℝ) (z+((0:ℝ):ℂ)*I):=by rwa [p]
    exact dz.comp_hasDerivAt 0 df
  have p : HasDerivAt (fun s:ℝ=>(z.re+s)^2+z.im^4-z.im^2) (2*z.re) 0:=by
    convert ((((hasDerivAt_id' (0:ℝ)).const_add z.re).pow 2).add_const (z.im^4)).sub_const (z.im^2) using 1; simp
  have q : HasDerivAt (fun s:ℝ=>z.re^2+(z.im+s)^4-(z.im+s)^2) (4*z.im^3-2*z.im) 0:=by
    have dd:HasDerivAt (fun s:ℝ=>z.im+s) 1 0:=(hasDerivAt_id' (0:ℝ)).const_add z.im
    convert ((dd.pow 4).const_add (z.re^2)).sub (dd.pow 2) using 1; simp
  have xeq:=p.unique (by simpa [spinPlanarMorseHeight] using dx)
  have yeq:=q.unique (by simpa [spinPlanarMorseHeight] using dy)
  have xr:z.re=0:=by linarith
  have yi:z.im≠0:=fun hy=>nz (Complex.ext xr hy)
  have prod:z.im*(4*z.im^2-2)=0:=by linarith only [yeq,show z.im*(4*z.im^2-2)=4*z.im^3-2*z.im by ring]
  have i2:=eq_zero_of_ne_zero_of_mul_left_eq_zero yi prod
  have b:=hz.1
  change 0-1/8≤z.re^2+z.im^4-z.im^2 at b
  nlinarith [show z.im^4=(z.im^2)^2 by ring]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinPlanarMorse_band_compact
#print axioms TwoAxisHelicoid.Paper.spinPlanarMorse_band_regular
