import TwoAxisHelicoid.PaperJointLogHornContinuation
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Metric Filter Topology Function Complex
open scoped Topology

theorem isPreconnected_logAngularHorn {α X:ℝ}(ap:0 < α)(xp:0≤X):IsPreconnected (logAngularHorn α X):=by
  let W(x:ℝ):=x*x^α
  have cw:Continuous W:=continuous_id.mul (continuous_id.rpow_const (fun _=>Or.inr ap.le))
  have wp(x:ℝ)(xx:X < x):0 < W x:=by have p:=xp.trans_lt xx;exact mul_pos p (Real.rpow_pos_of_pos p _)
  let f(s:ℝ×ℝ):ℂ:=(s.1:ℂ)+(W s.1*s.2) • I
  have cf:Continuous f:=(Complex.continuous_ofReal.comp continuous_fst).add (((cw.comp continuous_fst).mul continuous_snd).smul continuous_const)
  have re(s:ℝ×ℝ):(f s).re=s.1:=by simp [f]
  have im(s:ℝ×ℝ):(f s).im=W s.1*s.2:=by simp [f]
  have eq:f '' ((Ioi X) ×ˢ (Ioo (-1:ℝ) 1))=logAngularHorn α X:=by
    ext z
    constructor
    · rintro ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
      have pos:=wp x hx
      change X < (f (x,y)).re ∧ |(f (x,y)).im| < W (f (x,y)).re
      rw [re,im,abs_mul,abs_of_pos pos]
      exact ⟨hx,by simpa only [mul_one] using mul_lt_mul_of_pos_left (abs_lt.mpr hy) pos⟩
    · rintro ⟨hx,hy⟩
      have pos:=wp z.re hx
      refine ⟨(z.re,z.im/W z.re),⟨hx,abs_lt.mp ?_⟩,?_⟩
      · rw [abs_div,abs_of_pos pos];exact (div_lt_one pos).mpr hy
      · apply Complex.ext
        · rw [re]
        · rw [im];dsimp only;field_simp
  rw [←eq]
  exact ((convex_Ioi (𝕜:=ℝ) X).isPreconnected.prod (convex_Ioo (𝕜:=ℝ) (-1:ℝ) 1).isPreconnected).image f cf.continuousOn

/-- Continuous clipping into a wider horn which fixes every point on
a sufficiently far narrower horn, including its whole center ray. -/
theorem retract_into_wider_logAngularHorn {α X:ℝ}(ap:0 < α)(xp:1≤X):
    ∃Y:ℝ,X < Y ∧ ∃G:ℂ→ℂ,Continuous G ∧ (∀z,G z∈logAngularHorn α X) ∧
      ∀z∈logAngularHorn (α/2) Y,G z=z:=by
  have a':0 < α/2:=half_pos ap
  obtain ⟨T,hu⟩:=tendsto_atTop_atTop.mp (tendsto_rpow_atTop a') 2
  let Y:=max (X+1) T
  have XY:X < Y:=lt_of_lt_of_le (by linarith) (le_max_left _ _)
  let x(z:ℂ):=max (X+1) z.re
  let w(z:ℂ):=x z*(x z)^α/2
  have xx(z:ℂ):X < x z:=lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have pos(z:ℂ):0 < x z:=zero_lt_one.trans (xp.trans_lt (xx z))
  have wp(z:ℂ):0 < w z:=half_pos (mul_pos (pos z) (Real.rpow_pos_of_pos (pos z) _))
  have cx:Continuous x:=continuous_const.max Complex.continuous_re
  have cw:Continuous w:=(cx.mul (cx.rpow_const (fun _=>Or.inr ap.le))).div_const _
  let t(z:ℂ):=min (w z) (max (-w z) z.im)
  have ct:Continuous t:=cw.min (cw.neg.max Complex.continuous_im)
  let G(z:ℂ):ℂ:=(x z:ℂ)+t z • I
  have cg:Continuous G:=(Complex.continuous_ofReal.comp cx).add (ct.smul continuous_const)
  have re(z:ℂ):(G z).re=x z:=by simp [G]
  have im(z:ℂ):(G z).im=t z:=by simp [G]
  refine ⟨Y,XY,G,cg,?_,?_⟩
  · intro z
    have lb:-w z≤t z:=le_min (by linarith [wp z]) (le_max_left _ _)
    have ub:t z≤w z:=min_le_left _ _
    refine ⟨(re z) ▸ xx z,?_⟩
    rw [re,im]
    have abs:=abs_le.mpr ⟨lb,ub⟩
    dsimp [w] at abs
    linarith [mul_pos (pos z) (Real.rpow_pos_of_pos (pos z) α)]
  intro z hz
  have xx':x z=z.re:=max_eq_right ((le_max_left _ _).trans hz.1.le)
  have zp:0 < z.re:=xx' ▸ pos z
  have huge:2≤z.re^(α/2):=hu _ ((le_max_right _ _).trans hz.1.le)
  have poweq:z.re^α=(z.re^(α/2))^2:=by
    calc
      z.re^α=z.re^(α/2+α/2):=by congr 1;ring
      _ = _:=by rw [Real.rpow_add zp];ring
  have small:|z.im|≤w z:=by
    have le:=mul_le_mul_of_nonneg_left huge (Real.rpow_nonneg zp.le (α/2))
    have cmp:z.re^(α/2)≤z.re^α/2:=by rw [poweq];nlinarith
    rw [show w z=z.re*(z.re^α/2) by dsimp [w];rw [xx'];ring]
    exact hz.2.le.trans (mul_le_mul_of_nonneg_left cmp zp.le)
  apply Complex.ext
  · rw [re,xx']
  · rw [im];change min (w z) (max (-w z) z.im)=z.im
    rw [max_eq_right (abs_le.mp small).1,min_eq_right (abs_le.mp small).2]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.isPreconnected_logAngularHorn
#print axioms TwoAxisHelicoid.Paper.retract_into_wider_logAngularHorn
