import TwoAxisHelicoid.PaperFiniteAxialGapsHaveDisjointHarmonicBoundaryData
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology ComplexConjugate
/-- If opposite boundary faces have no common harmonic mass, then the
conjugate height is unbounded below. The test is the imaginary part
of an exponential of the genuine complex height. -/
theorem disjoint_height_faces_force_unbounded_negative_conjugate
    {H:ℂ→ℂ}{lo hi:ℝ}(an:AnalyticOnNhd ℂ H complexUnitDisk)
    (range:∀z∈complexUnitDisk,(H z).re∈Ioo lo hi)
    (disj:∀u:ℂ→ℝ,HarmonicOnNhd u complexUnitDisk →
      (∀z∈complexUnitDisk,0≤u z ∧ u z≤(H z).re-lo ∧ u z≤hi-(H z).re) →
      ∀z∈complexUnitDisk,u z=0):
    ∀B:ℝ,∃z∈complexUnitDisk,(H z).im<B:=by
  intro B
  by_contra! bounded
  have zero:(0:ℂ)∈complexUnitDisk:=by simp
  have order:=lt_trans (range 0 zero).1 (range 0 zero).2
  let s:=Real.pi/(hi-lo)
  have sp:0<s:=div_pos Real.pi_pos (sub_pos.mpr order)
  have span:s*(hi-lo)=Real.pi:=div_mul_cancel₀ _ (sub_ne_zero.mpr order.ne')
  let F:=fun z:ℂ=>Complex.exp ((s:ℂ)*I*(H z-(lo:ℂ)))
  let D:=Real.exp (-(s*B))
  let K:=s*D
  have Dp:0<D:=Real.exp_pos _
  have Kp:0<K:=mul_pos sp Dp
  let u:=fun z=>(F z).im/K
  have harmonic:HarmonicOnNhd u complexUnitDisk:=by
    intro z hz
    have fa:AnalyticAt ℂ F z:=((analyticAt_const.mul ((an z hz).sub analyticAt_const))).cexp
    have a:AnalyticAt ℂ (fun z=>F z/(K:ℂ)) z:=fa.div analyticAt_const (by exact_mod_cast Kp.ne')
    have eq:u=fun z=>(F z/(K:ℂ)).im:=funext fun z=>by simp [u,Complex.div_ofReal_im]
    exact eq ▸ a.harmonicAt_im
  have value(z:ℂ):(F z).im=Real.exp (-(s*(H z).im))*Real.sin (s*((H z).re-lo)):=by
    change (Complex.exp _).im=_
    rw [Complex.exp_im]
    simp [Complex.mul_re,Complex.mul_im]
  have uval(z:ℂ)(hz:z∈complexUnitDisk):0<u z ∧ u z≤(H z).re-lo ∧ u z≤hi-(H z).re:=by
    let b:=s*((H z).re-lo)
    have bp:0<b:=mul_pos sp (sub_pos.mpr (range z hz).1)
    have rem:Real.pi-b=s*(hi-(H z).re):=by dsimp [b];linarith only [span]
    have bπ:b<Real.pi:=sub_pos.mp (rem ▸ mul_pos sp (sub_pos.mpr (range z hz).2))
    have ps:0<Real.sin b:=Real.sin_pos_of_pos_of_lt_pi bp bπ
    have E:Real.exp (-(s*(H z).im))≤D:=Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (bounded z hz) sp.le))
    have ub:Real.exp (-(s*(H z).im))*Real.sin b≤D*Real.sin b:=mul_le_mul_of_nonneg_right E ps.le
    have small:Real.sin b≤b:=Real.sin_le bp.le
    have small':Real.sin b ≤ s*(hi-(H z).re):=by
      rw [←rem,←Real.sin_pi_sub b];exact Real.sin_le (sub_nonneg.mpr bπ.le)
    dsimp only [u]
    rw [value]
    refine ⟨div_pos (mul_pos (Real.exp_pos _) ps) Kp,(div_le_iff₀ Kp).mpr ?_,(div_le_iff₀ Kp).mpr ?_⟩
    · calc _≤D*b:=ub.trans (mul_le_mul_of_nonneg_left small Dp.le)
           _=_:=by dsimp [K,b];ring
    · calc _≤D*(s*(hi-(H z).re)):=ub.trans (mul_le_mul_of_nonneg_left small' Dp.le)
           _=_:=by dsimp [K];ring
  have vanish:=disj u harmonic (fun z hz=>⟨(uval z hz).1.le,(uval z hz).2⟩) 0 zero
  exact (uval 0 zero).1.ne' vanish
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.disjoint_height_faces_force_unbounded_negative_conjugate
