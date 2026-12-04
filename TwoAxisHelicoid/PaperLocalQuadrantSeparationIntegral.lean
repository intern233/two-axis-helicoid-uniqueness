import TwoAxisHelicoid.PaperOrderedQuadrantSeparationIntegral
import TwoAxisHelicoid.PaperSmoothTailQuadrantExtension

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex MeasureTheory
open scoped Topology ContDiff Interval

/-- Only local smoothness in the open signed quadrant is required for
the actual radial separation estimate. -/
theorem local_quadrant_separation_integral_of_flux (u v:ℂ→ℝ){k σ C d x y M:ℝ}
    (kn:k≠0)(σn:σ=1 ∨ σ= -1)(hx:2 < x)(hy:2 < y/k)(hc:0≤C)(hd:0 < d)
    (col:∀z:ℂ,z.re=x → 2 < z.im/k → |v z|≤M)
    (data:∀z:ℂ,0 < z.re → 0 < z.im/k →
      ContDiffAt ℝ ∞ u z ∧ ContDiffAt ℝ ∞ v z ∧ 0 < u (z+k • I) ∧ u (z+k • I) < u z ∧
      |σ*fderiv ℝ v z 1+fderiv ℝ u z I|≤C*Real.exp (-d*z.re) ∧
      |σ*fderiv ℝ v z I-fderiv ℝ u z 1|≤C*Real.exp (-d*z.re)):
    ∃B:ℝ,∀t:ℝ,0≤t → (∫s in (0:ℝ)..t,u ⟨x+s,y⟩-u ((⟨x+s,y⟩:ℂ)+k • I))≤B:=by
  obtain ⟨f,sf,fu⟩:=smooth_extension_on_signed_quadrant_tail u kn (fun z a b=>(data z a b).1)
  obtain ⟨g,sg,gv⟩:=smooth_extension_on_signed_quadrant_tail v kn (fun z a b=>(data z a b).2.1)
  let τ:ℝ:=if 0 < k then 1 else -1
  have τn:|τ|=1:=by dsimp [τ];split <;> norm_num
  have tk:0 < τ/k:=by
    dsimp [τ];split_ifs with p
    · exact div_pos zero_lt_one p
    · exact div_pos_of_neg_of_neg (by norm_num) (lt_of_le_of_ne (le_of_not_gt p) kn)
  have sk:k=|k| *τ:=by
    dsimp [τ];split_ifs with p
    · simp [abs_of_pos p]
    · simp [abs_of_nonpos (le_of_not_gt p)]
  have sn:|σ|=1:=by rcases σn with rfl|rfl <;> norm_num
  have shift(z:ℂ)(a:2 < z.re)(b:2 < z.im/k):f (z+k • I)=u (z+k • I):=by
    apply (fu _ (by simpa using a) _).eq_of_nhds
    simpa only [mul_one] using signed_angular_translate_tail kn z b 1 zero_le_one
  obtain ⟨B,bound⟩:=ordered_quadrant_separation_integral_bounded f g sf sg kn τn sn tk sk hx hy hc hd
    (fun z c e=>(gv z (c ▸ hx) e).eq_of_nhds ▸ col z c e) (by
      intro z a b
      obtain ⟨_,_,p,o,ex,ey⟩:=data z (by linarith) (by linarith)
      rw [shift z a b,(fu z a b).eq_of_nhds,(fu z a b).fderiv_eq,(gv z a b).fderiv_eq]
      exact ⟨p,o,ex,ey⟩)
  refine ⟨B,?_⟩
  intro t pt
  apply le_trans _ (bound t pt)
  apply le_of_eq
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le pt] at hs
  have a:2 < x+s:=by linarith [hs.1]
  dsimp only
  rw [(fu (⟨x+s,y⟩:ℂ) a hy).eq_of_nhds,shift (⟨x+s,y⟩:ℂ) a hy]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.local_quadrant_separation_integral_of_flux
