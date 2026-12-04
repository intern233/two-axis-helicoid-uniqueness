import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function

/-- Below a fixed cone, an inward step reduces radius faster than
height and has flux error proportional to radius. Uniform polar-cap
control then bounds the flux on the whole leaf. -/
theorem inward_cone_flux_comparison {M:Type*}(U:Set M)(h p F:M→ℝ)
    {θ q a b C D:ℝ}(tp:0<θ)(qp:0<q)(qa:q<a)(q1:q<1)(bp:0≤b)(cp:0≤C)
    (pos:∀y∈U,0<h y)(pr:∀y∈U,0≤p y)
    (high:∀y∈U,θ*p y≤h y→|F y|≤C*(p y+h y))
    (step:∀y∈U,h y<θ*p y→∃z∈U,p z=q*p y ∧ a*h y≤h z ∧ h z≤b*h y ∧ |F y-F z|≤D*p y):
    ∃T:ℝ,0<T ∧ ∀y∈U,|F y|≤T*(p y+h y):=by
  let T:=max (D/(1-q)) (max (D+C*(q+b*θ)) (C+1))
  have ap:=qp.trans qa
  have t₁:D≤(1-q)*T:=by
    have b₁:=show D/(1-q)≤T from le_max_left _ _
    simpa only [mul_comm T] using (div_le_iff₀ (sub_pos.mpr q1)).mp b₁
  have t₂:D+C*(q+b*θ)≤T:=(le_max_left _ _).trans (le_max_right _ _)
  have t₃:C+1≤T:=(le_max_right _ _).trans (le_max_right _ _)
  have tp':0<T:=by linarith
  let V:={r:ℝ|∃y∈U,h y<θ*p y ∧ T*p y < |F y| ∧ r=h y/p y}
  have lo {y:M}(hy:y∈U)(low:h y<θ*p y):0<p y:=by
    by_contra! non
    exact (pos y hy).not_ge (low.le.trans (mul_nonpos_of_nonneg_of_nonpos tp.le non))
  have upper:BddAbove V:=⟨θ,fun r hr=>by
    obtain ⟨y,hy,low,_,rfl⟩:=hr
    exact (div_le_iff₀ (lo hy low)).mpr low.le⟩
  have propagate(r:ℝ)(hr:r∈V):∃s∈V,a*r≤q*s:=by
    obtain ⟨y,hy,low,bad,rfl⟩:=hr
    obtain ⟨z,hz,radius,lower,upperH,err⟩:=step y hy low
    have py:=lo hy low
    have pz:0<p z:=radius ▸ mul_pos qp py
    have tr:|F y|≤|F y-F z|+|F z|:=by simpa only [sub_add_cancel] using abs_add_le (F y-F z) (F z)
    have above:T*p z < |F z|:=by
      rw [radius]
      nlinarith [mul_le_mul_of_nonneg_right t₁ py.le]
    have lowz:h z<θ*p z:=by
      by_contra! highz
      have b₀:=high z hz highz
      have highH:=upperH.trans (mul_le_mul_of_nonneg_left low.le bp)
      rw [radius] at b₀
      nlinarith [mul_le_mul_of_nonneg_left highH cp,mul_le_mul_of_nonneg_right t₂ py.le]
    refine ⟨h z/p z,⟨z,hz,lowz,above,rfl⟩,?_⟩
    rw [radius,show q*(h z/(q*p y))=h z/p y by field_simp [qp.ne',py.ne'],←mul_div_assoc]
    exact (div_le_div_iff_of_pos_right py).mpr lower
  have empty:V=∅:=by
    by_contra notempty
    obtain ⟨r,hr⟩:=Set.nonempty_iff_ne_empty.mpr notempty
    have rp:0<r:=by obtain ⟨y,hy,low,_,rfl⟩:=hr;exact div_pos (pos y hy) (lo hy low)
    have sp:=rp.trans_le (le_csSup upper hr)
    have all:sSup V≤(q*sSup V)/a:=csSup_le ⟨r,hr⟩ (by
      intro t ht
      obtain ⟨v,hv,less⟩:=propagate t ht
      apply (le_div_iff₀ ap).mpr
      rw [mul_comm]
      exact less.trans (mul_le_mul_of_nonneg_left (le_csSup upper hv) qp.le))
    have wrong: sSup V*a≤q*sSup V:=(le_div_iff₀ ap).mp all
    nlinarith [mul_pos (sub_pos.mpr qa) sp]
  refine ⟨T,tp',?_⟩
  intro y hy
  by_cases low:h y<θ*p y
  · have good:|F y|≤T*p y:=by
      by_contra! neg
      have inside:h y/p y∈V:=⟨y,hy,low,neg,rfl⟩
      rw [empty] at inside;exact inside
    exact good.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (pos y hy).le) tp'.le)
  · exact (high y hy (le_of_not_gt low)).trans (mul_le_mul_of_nonneg_right (by linarith) (add_nonneg (pr y hy) (pos y hy).le))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.inward_cone_flux_comparison
