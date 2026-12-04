import TwoAxisHelicoid.RectangleRealPartBound
import Mathlib.Tactic
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Function Metric
open scoped Topology
/-- A holomorphic function on the inner half of a rectangle cannot
have real part tending uniformly to positive infinity on an open
arc of its straight edge. A quadratic harmonic barrier proves this
without any boundary continuity or Hardy-class assumption. -/
theorem no_uniform_positive_real_part_on_open_edge {W:ℂ→ℂ} {A:ℝ} (ap:0<A)
    (hol:∀z:ℂ,0<z.re→z.re<A→|z.im|<A→DifferentiableAt ℂ W z) :
    ¬∀B:ℝ,∃d:ℝ,0<d ∧ ∀z:ℂ,0<z.re→z.re<d→|z.im|≤A/2→B<(W z).re := by
  intro esc
  obtain ⟨d,dp,low⟩:=esc 0
  let T:=min A d/4
  have tp:0<T:=by dsimp [T];positivity
  have ta:T<A/2:=by dsimp [T];linarith [min_le_left A d]
  have td:T<d:=by dsimp [T];linarith [min_le_right A d]
  let z₀:ℂ:=(T/4:ℝ)
  let b:=5*T^2/16
  have bp:0<b:=by dsimp [b];positivity
  let s:=(|(W z₀).re|+1)/b
  have sp:0<s:=by dsimp [s];positivity
  have sd:s*b=|(W z₀).re|+1:=div_mul_cancel₀ _ bp.ne'
  obtain ⟨h,hp,large⟩:=esc (s*T^2)
  let δ:=min h T/8
  have δp:0<δ:=by dsimp [δ];positivity
  have δh:δ<h:=by dsimp [δ];linarith [min_le_left h T]
  have δt:δ<T/4:=by dsimp [δ];linarith [min_le_right h T]
  let G:=fun z:ℂ=>W z-(s:ℂ)*((z-(T:ℂ))^2-(T^2/4:ℝ))
  have eval (z:ℂ): (G z).re = (W z).re-s*((z.re-T)^2-z.im^2-T^2/4) := by
    simp [G,pow_two,Complex.mul_re,Complex.sub_re,Complex.sub_im]
  have axes (x y:ℝ) (hx:x∈Icc δ T) (hy:y∈Icc (-T) T) :
      0≤(W ⟨x,y⟩).re := (low _ (δp.trans_le hx.1) (hx.2.trans_lt td) ((abs_le.mpr hy).trans ta.le)).le
  have sq (x:ℝ) (hx:x∈Icc δ T) : (x-T)^2≤T^2 := by
    nlinarith [mul_nonneg (δp.trans_le hx.1).le (show 0≤2*T-x by linarith [hx.2])]
  have vert (x:ℝ) (hx:x∈({δ,T}:Set ℝ)) (y:ℝ) (hy:y∈Icc (-T) T):0≤(G ⟨x,y⟩).re := by
    rw [eval]
    rcases hx with hx|hx
    · subst x
      have big:=large (⟨δ,y⟩:ℂ) δp δh ((abs_le.mpr hy).trans ta.le)
      change 0≤(W ⟨δ,y⟩).re-s*((δ-T)^2-y^2-T^2/4)
      nlinarith [mul_nonneg sp.le (sq_nonneg y),mul_nonneg sp.le (sq_nonneg T),
        mul_le_mul_of_nonneg_left (sq δ ⟨le_rfl,by linarith⟩) sp.le]
    · change x=T at hx
      subst x
      have base:=axes T y ⟨by linarith,le_rfl⟩ hy
      change 0≤(W ⟨T,y⟩).re-s*((T-T)^2-y^2-T^2/4)
      nlinarith [mul_nonneg sp.le (sq_nonneg y),mul_nonneg sp.le (sq_nonneg T)]
  have horiz (y:ℝ) (hy:y∈({-T,T}:Set ℝ)) (x:ℝ) (hx:x∈Icc δ T):0≤(G ⟨x,y⟩).re := by
    rw [eval]
    rcases hy with hy|hy
    · subst y
      change 0≤(W ⟨x,-T⟩).re-s*((x-T)^2-(-T)^2-T^2/4)
      nlinarith [axes x (-T) hx ⟨le_rfl,by linarith⟩,
        mul_le_mul_of_nonneg_left (sq x hx) sp.le,mul_nonneg sp.le (sq_nonneg T)]
    · change y=T at hy
      subst y
      change 0≤(W ⟨x,T⟩).re-s*((x-T)^2-T^2-T^2/4)
      nlinarith [axes x T hx ⟨by linarith,le_rfl⟩,
        mul_le_mul_of_nonneg_left (sq x hx) sp.le,mul_nonneg sp.le (sq_nonneg T)]
  have df (z:ℂ) (hx:z.re∈Icc δ T) (hy:z.im∈Icc (-T) T) : DifferentiableAt ℂ G z := by
    have dw:=hol z (δp.trans_le hx.1) (by linarith [hx.2]) (by linarith [abs_le.mpr hy])
    dsimp [G]; fun_prop
  have bound:=rectangle_real_lower_bound (show δ≤T by linarith) (show -T≤T by linarith) df vert horiz z₀
    (show T/4∈Icc δ T from ⟨δt.le,by linarith⟩) (show (0:ℝ)∈Icc (-T) T from ⟨by linarith,by linarith⟩)
  rw [eval] at bound
  change 0≤(W z₀).re-s*((T/4-T)^2-0^2-T^2/4) at bound
  have valAt:(T/4-T)^2-0^2-T^2/4=b:=by dsimp [b];ring
  rw [valAt,sd] at bound
  linarith [le_abs_self (W z₀).re]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.no_uniform_positive_real_part_on_open_edge

