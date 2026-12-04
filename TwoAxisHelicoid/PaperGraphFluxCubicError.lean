import TwoAxisHelicoid.PaperConnectedFluxOrientation

noncomputable section
namespace TwoAxisHelicoid.Paper

/-- The physical minimal-graph flux differs from the planar
quarter-turned height differential only by the cubic slope error.
The denominator is the squared projected radius. -/
theorem log_minimal_graph_flux_cubic_error {S H a b v w σ:ℝ}
    (sp:0<S)(hp:0≤H)(ha:|a|≤H)(hb:|b|≤H)(sign:σ=1 ∨ σ= -1)
    (fx:Real.sqrt (1+(a^2+b^2)/S)*v= -σ*b)
    (fy:Real.sqrt (1+(a^2+b^2)/S)*w=σ*a):
    |σ*v+b|≤H^3/S ∧ |σ*w-a|≤H^3/S:=by
  let W:=Real.sqrt (1+(a^2+b^2)/S)
  have qn:0≤(a^2+b^2)/S:=by positivity
  have Wsq:W^2=1+(a^2+b^2)/S:=Real.sq_sqrt (by linarith)
  have W1:1≤W:=by nlinarith [Real.sqrt_nonneg (1+(a^2+b^2)/S)]
  have pos:0<W:=zero_lt_one.trans_le W1
  have sm:W-1≤(a^2+b^2)/S/2:=by nlinarith [sq_nonneg (W-1)]
  have qa:a^2≤H^2:=by rw [←sq_abs a];exact sq_le_sq₀ (abs_nonneg _) hp |>.mpr ha
  have qb:b^2≤H^2:=by rw [←sq_abs b];exact sq_le_sq₀ (abs_nonneg _) hp |>.mpr hb
  have er:W-1≤H^2/S:=sm.trans (by field_simp;linarith)
  have one(x y:ℝ)(eq:W*x=y)(yy:|y|≤H):|x-y|≤H^3/S:=by
    have xy:|x|≤H:=by
      have a:=yy
      rw [←eq,abs_mul,abs_of_pos pos] at a
      exact (by calc |x|=1*|x|:=(one_mul _).symm
                     _≤W*|x|:=mul_le_mul_of_nonneg_right W1 (abs_nonneg _)
                     _≤H:=a)
    calc
      |x-y|=|x*(W-1)|:=by rw [←eq,show x-W*x= -(x*(W-1)) by ring,abs_neg]
      _=|x| * (W-1):=by rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr W1)]
      _≤H*(H^2/S):=mul_le_mul xy er (sub_nonneg.mpr W1) hp
      _=H^3/S:=by ring
  have e:W*(σ*v)= -b:=by change W*v= -σ*b at fx; rcases sign with rfl|rfl <;> linarith
  have f:W*(σ*w)=a:=by change W*w=σ*a at fy; rcases sign with rfl|rfl <;> linarith
  exact ⟨by simpa only [sub_neg_eq_add] using one (σ*v) (-b) e (by rwa [abs_neg]),one _ _ f ha⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.log_minimal_graph_flux_cubic_error
