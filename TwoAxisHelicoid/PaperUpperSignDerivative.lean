import TwoAxisHelicoid.PaperPositiveDiskBoundary
import Mathlib.Analysis.Calculus.Deriv.MeanValue

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric Topology
open scoped Topology

/-- Where a holomorphic function is real on the diameter and takes the upper
half-disk into the upper half-plane, its derivative on that diameter is strictly
positive real. The boundary-contact argument uses an actual interior tangent disk. -/
theorem positive_real_derivative_on_diameter {H : ℂ → ℂ} {x ε : ℝ} (ep : 0<ε)
    (diff : ∀ z∈ball (x:ℂ) ε, DifferentiableAt ℂ H z)
    (realpart : ∀ t : ℝ, (t:ℂ)∈ball (x:ℂ) ε → (H t).im=0)
    (positive : ∀ z∈ball (x:ℂ) ε, 0<z.im → 0<(H z).im) :
    0 < (deriv H (x:ℂ)).re ∧ (deriv H (x:ℂ)).im=0 := by
  have dx := diff _ (mem_ball_self ep)
  have rx := realpart x (mem_ball_self ep)
  have tang : HasDerivAt (fun t : ℝ => H (t:ℂ)) (deriv H (x:ℂ)) x := by
    simpa only [ofReal_one,one_smul,Function.comp_def] using! dx.hasDerivAt.scomp x (hasDerivAt_id x).ofReal_comp
  have di : HasDerivAt (fun t : ℝ => (H (t:ℂ)).im) (deriv H (x:ℂ)).im x :=
    imCLM.hasFDerivAt.comp_hasDerivAt x tang
  have reals : (fun t : ℝ => (H (t:ℂ)).im) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [Complex.continuous_ofReal.continuousAt.tendsto.eventually (ball_mem_nhds (x:ℂ) ep)] with t ht
    exact realpart t ht
  have im0 : (deriv H (x:ℂ)).im=0 := (di.congr_of_eventuallyEq reals.symm).unique (hasDerivAt_const x 0)
  let y := fun t : ℝ => (x:ℂ)+I*(t:ℂ)
  have dy : HasDerivAt y I 0 := by simpa [y] using ((hasDerivAt_id (0:ℝ)).ofReal_comp.const_mul I).const_add (x:ℂ)
  have y0 : y 0=(x:ℂ) := by simp [y]
  have dhy : HasDerivAt (fun t : ℝ => (H (y t)).im) (deriv H (x:ℂ)).re 0 := by
    have hh : HasDerivAt H (deriv H (x:ℂ)) (y 0) := y0.symm ▸ dx.hasDerivAt
    have d := imCLM.hasFDerivAt.comp_hasDerivAt (0:ℝ) (hh.scomp 0 dy)
    change HasDerivAt (fun t : ℝ => (H (y t)).im) ((I*deriv H (x:ℂ)).im) 0 at d
    simpa only [Complex.I_mul_im] using d
  have nonneg : 0≤(deriv H (x:ℂ)).re := by
    apply ge_of_tendsto dhy.tendsto_slope_zero_right
    have bmem : ∀ᶠ t in 𝓝[>] (0:ℝ), y t∈ball (x:ℂ) ε :=
      (dy.continuousAt.tendsto.eventually (y0.symm ▸ ball_mem_nhds (x:ℂ) ep)).filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin,bmem] with t ht hmem
    have yi : 0 < (y t).im := by simpa [y] using (show 0<t from ht)
    simp only [zero_add,y0,rx,sub_zero,smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr (show 0<t from ht).le) (positive _ hmem yi).le
  let R := ε/2
  have rp : 0<R := half_pos ep
  let p := y R
  have rad : dist (x:ℂ) p=R := by
    simp [p,y,dist_comm (x:ℂ),dist_eq_norm,abs_of_pos rp]
  have point (z : ℂ) (hz : z∈ball p R) : z ∈ ball (x:ℂ) ε ∧ 0<z.im := by
    have left : dist z p<R := hz
    have ipp : p.im=R := by simp [p,y]
    have ni := Complex.abs_im_le_norm (z-p)
    rw [sub_im,ipp,← dist_eq_norm] at ni
    refine ⟨?_,?_⟩
    · rw [mem_ball]
      have tr := dist_triangle z p (x:ℂ)
      rw [dist_comm p,rad] at tr
      dsimp only [R] at left tr
      linarith
    · linarith [(abs_lt.mp (ni.trans_lt left)).1]
  let Q := fun z => -I * H z
  have reQ (z : ℂ) : (Q z).re=(H z).im := by simp [Q]
  have dQ := dx.hasDerivAt.const_mul (-I)
  have g := positive_disk_boundary_gradient rp rad
    (fun z hz => ((diff z (point z hz).1).const_mul (-I)).differentiableWithinAt)
    (fun z hz => (reQ z).symm ▸ positive z (point z hz).1 (point z hz).2)
    ((reQ (x:ℂ)).trans rx) dQ.differentiableAt
  have center := positive p (point p (mem_ball_self rp)).1 (point p (mem_ball_self rp)).2
  refine ⟨lt_of_le_of_ne nonneg ?_,im0⟩
  intro bad
  have zz : deriv H (x:ℂ)=0 := Complex.ext (by simpa using bad.symm) (by simpa using im0)
  change (Q p).re ≤ 2*R*‖deriv Q (x:ℂ)‖ at g
  rw [reQ,show deriv Q (x:ℂ) = -I*deriv H (x:ℂ) from dQ.deriv,zz,mul_zero,norm_zero,mul_zero] at g
  exact center.not_ge g

end TwoAxisHelicoid.Paper
