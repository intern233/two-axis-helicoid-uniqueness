import TwoAxisHelicoid.PaperDyadicAngularContinuation
import TwoAxisHelicoid.PaperSuperlinearAngularCost

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Metric Filter Topology Function Complex
open scoped Topology

/-- From sufficiently low points on the circle of radius at least
exp(x), both angular directions lift over a full interval of width
2 x^(1+α), with uniform exponential room along the lifted curve. -/
theorem superlinear_angular_lifts_of_dyadic_oscillation {M:Type*}[TopologicalSpace M][T2Space M]
    (P:M→ℂ)(h:M→ℝ)(cp:Continuous P)(ch:Continuous h)(hp:∀v,0 < h v)
    {δ q D η:ℝ}(dp:0 < δ)(qp:0 < q)(qs:q < 1)(ep:0 < D)(et:0 < η)(j₀:ℕ)
    (loc:IsLocalHomeomorphOn P {v:M|h v < δ*‖P v‖})
    (disks:∀j:ℕ,j₀≤j → let n:ℕ:=2^(2*j+1)+1
      ∀v:M,(2*Real.exp 1)^n*h v < η*‖P v‖ →
      ∃F:C(closedBall (0:ℂ) 1,M),F ⟨0,by simp⟩=v ∧
        ∀z,P (F z)=Complex.exp z*P v ∧ |h (F z)-h v|≤D*q^j*h v):
    ∃α X:ℝ,0 < α ∧ 1≤X ∧ ∀x:ℝ,X≤x → ∀y:M,h y≤Real.exp (x/4) → Real.exp x≤‖P y‖ →
      ∃G:C(Icc (-1:ℝ) 1,M),G ⟨0,by constructor <;> norm_num⟩=y ∧
        ∀t,P (G t)=Complex.exp ((x*x^α*(t:ℝ)) • I)*P y ∧ h (G t)≤Real.exp (x/2):=by
  obtain ⟨θ,tp,J,cont⟩:=dyadic_angular_interval_of_low_disks P h cp ch hp dp qp qs ep et j₀ loc disks
  obtain ⟨α,X,ap,x1,cost⟩:=superlinear_dyadic_angular_cost qp qs ep tp J
  refine ⟨α,X,ap,x1,?_⟩
  intro x xx y h₀ p₀
  obtain ⟨j,N,hj,np,fit,small,low⟩:=cost x xx
  let lam:=1+D*q^j
  have lp:0≤lam:=by dsimp [lam];positivity
  have npos:0 < (N:ℝ):=by exact_mod_cast np
  have xp:0 < x:=zero_lt_one.trans_le (x1.trans xx)
  have ll:lam^N*h y≤lam^N*Real.exp (x/4):=mul_le_mul_of_nonneg_left h₀ (pow_nonneg lp _)
  obtain ⟨G,g0,gr⟩:=cont j hj N y ((mul_le_mul_of_nonneg_left ll (by positivity)).trans_lt
    (low.trans_le (mul_le_mul_of_nonneg_left p₀ tp.le)))
  let c:=x*x^α/N
  have c0:0≤c:=by dsimp [c];positivity
  have c1:c≤1:=(div_le_one npos).mpr fit
  let scale(t:Icc (-1:ℝ) 1):Icc (-1:ℝ) 1:=⟨c*t,by
    apply abs_le.mp
    rw [abs_mul,abs_of_nonneg c0]
    exact (mul_le_mul_of_nonneg_left (abs_le.mpr t.2) c0).trans (by simpa only [mul_one] using c1)⟩
  have cs:Continuous scale:=(continuous_const.mul continuous_subtype_val).subtype_mk _
  refine ⟨⟨G ∘ scale,G.continuous.comp cs⟩,?_,?_⟩
  · apply Eq.trans _ g0
    apply congrArg G
    exact Subtype.ext (mul_zero _)
  intro t
  have id:(N:ℝ)*(scale t:ℝ)=x*x^α*(t:ℝ):=by
    change (N:ℝ)*(x*x^α/N*(t:ℝ))=_
    field_simp
  exact ⟨(gr (scale t)).1.trans (by rw [id]),(gr (scale t)).2.trans (ll.trans small)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.superlinear_angular_lifts_of_dyadic_oscillation
