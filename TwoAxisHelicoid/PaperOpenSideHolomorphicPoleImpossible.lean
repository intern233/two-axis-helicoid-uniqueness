import TwoAxisHelicoid.PaperOpenSideHarmonicEscapeImpossible
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Function Metric Bornology
open scoped Topology ComplexOrder
private theorem rectangle_norm_bound {a b c d:ℝ} (ab:a≤b) (cd:c≤d) {G:ℂ→ℂ}
    (diff:∀z:ℂ,z.re∈Icc a b→z.im∈Icc c d→DifferentiableAt ℂ G z)
    (vert:∀x∈({a,b}:Set ℝ),∀y∈Icc c d,‖G ⟨x,y⟩‖≤1)
    (horiz:∀y∈({c,d}:Set ℝ),∀x∈Icc a b,‖G ⟨x,y⟩‖≤1) :
    ∀z:ℂ,z.re∈Icc a b→z.im∈Icc c d→‖G z‖≤1 := by
  let Q:=(Icc a b) ×ℂ (Icc c d)
  have bd:IsBounded Q := (isCompact_Icc:IsCompact (Icc a b)).isBounded.reProdIm (isCompact_Icc:IsCompact (Icc c d)).isBounded
  have cl:closure Q=Q:=by simp [Q,closure_reProdIm]
  have dg:DiffContOnCl ℂ G Q:=⟨fun z hz=>(diff z hz.1 hz.2).differentiableWithinAt,
    fun z hz=>(diff z (cl ▸ hz).1 (cl ▸ hz).2).continuousAt.continuousWithinAt⟩
  intro z zr zi
  apply norm_le_of_forall_mem_frontier_norm_le bd dg _ (cl.symm ▸ (show z∈Q from ⟨zr,zi⟩))
  intro w hw
  change w∈frontier ((Icc a b) ×ℂ (Icc c d)) at hw
  rw [frontier_reProdIm,closure_Icc,closure_Icc,frontier_Icc ab,frontier_Icc cd] at hw
  rcases hw with s|s
  · exact horiz _ s.2 _ s.1
  · exact vert _ s.1 _ s.2

/-- An open side of the domain cannot be a whole arc of poles of
a holomorphic scalar function. No continuous extension at any point of
that side, and no absence of zeros away from the edge, is assumed. -/
theorem no_uniform_holomorphic_norm_on_open_edge {W:ℂ→ℂ} {A:ℝ} (ap:0<A)
    (hol:∀z:ℂ,0<z.re→z.re<A→|z.im|<A→DifferentiableAt ℂ W z) :
    ¬∀B:ℝ,∃d:ℝ,0<d ∧ ∀z:ℂ,0<z.re→z.re<d→|z.im|≤A/2→B<‖W z‖ := by
  intro esc
  obtain ⟨d,dp,low⟩:=esc 1
  let T:=min A d/4
  have tp:0<T:=by dsimp [T];positivity
  have ta:T<A/2:=by dsimp [T];linarith [min_le_left A d]
  have td:T<d:=by dsimp [T];linarith [min_le_right A d]
  let z₀:ℂ:=(T/4:ℝ)
  let b:=5*T^2/16
  have bp:0<b:=by dsimp [b];positivity
  let s:=(‖W z₀‖+1)/b
  have sp:0<s:=by dsimp [s];positivity
  have sd:s*b=‖W z₀‖+1:=div_mul_cancel₀ _ bp.ne'
  obtain ⟨h,hp,large⟩:=esc (Real.exp (s*T^2))
  let δ:=min h T/8
  have δp:0<δ:=by dsimp [δ];positivity
  have δh:δ<h:=by dsimp [δ];linarith [min_le_left h T]
  have δt:δ<T/4:=by dsimp [δ];linarith [min_le_right h T]
  let G:=fun z:ℂ=>Complex.exp ((s:ℂ)*((z-(T:ℂ))^2-(T^2/4:ℝ)))/W z
  have eval (z:ℂ): ‖G z‖=Real.exp (s*((z.re-T)^2-z.im^2-T^2/4))/‖W z‖ := by
    simp [G,Complex.norm_exp,pow_two,Complex.mul_re,Complex.sub_re,Complex.sub_im]
  have axes (x y:ℝ) (hx:x∈Icc δ T) (hy:y∈Icc (-T) T) :
      1<‖W ⟨x,y⟩‖ := low _ (δp.trans_le hx.1) (hx.2.trans_lt td) ((abs_le.mpr hy).trans ta.le)
  have sq (x:ℝ) (hx:x∈Icc δ T) : (x-T)^2≤T^2 := by
    nlinarith [mul_nonneg (δp.trans_le hx.1).le (show 0≤2*T-x by linarith [hx.2])]
  have vert (x:ℝ) (hx:x∈({δ,T}:Set ℝ)) (y:ℝ) (hy:y∈Icc (-T) T):‖G ⟨x,y⟩‖≤1 := by
    rw [eval]
    rcases hx with hx|hx
    · subst x
      have big:=large (⟨δ,y⟩:ℂ) δp δh ((abs_le.mpr hy).trans ta.le)
      apply (div_le_one (zero_lt_one.trans (axes δ y ⟨le_rfl,by linarith⟩ hy))).mpr
      apply le_trans (Real.exp_le_exp.mpr (?_ : s*((δ-T)^2-y^2-T^2/4)≤s*T^2)) big.le
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq δ ⟨le_rfl,by linarith⟩,sq_nonneg y,sq_nonneg T]) sp.le
    · change x=T at hx
      subst x
      have largeT:=axes T y ⟨by linarith,le_rfl⟩ hy
      apply (div_le_one (zero_lt_one.trans largeT)).mpr
      apply (Real.exp_le_one_iff.mpr (?_ : s*((T-T)^2-y^2-T^2/4)≤0)).trans largeT.le
      exact mul_nonpos_of_nonneg_of_nonpos sp.le (by nlinarith [sq_nonneg y,sq_nonneg T])
  have horiz (y:ℝ) (hy:y∈({-T,T}:Set ℝ)) (x:ℝ) (hx:x∈Icc δ T):‖G ⟨x,y⟩‖≤1 := by
    have hy':y=-T ∨ y=T:=hy
    have iy:y∈Icc (-T) T:=by rcases hy' with q|q <;> rw [q] <;> constructor <;> linarith
    have yy:y^2=T^2:=by
      rcases hy' with q|q
      · rw [q];ring
      · rw [q]
    have lx:=axes x y hx iy
    rw [eval,div_le_one (zero_lt_one.trans lx)]
    apply (Real.exp_le_one_iff.mpr (?_ : s*((x-T)^2-y^2-T^2/4)≤0)).trans lx.le
    apply mul_nonpos_of_nonneg_of_nonpos sp.le
    nlinarith [sq x hx,sq_nonneg T]
  have df (z:ℂ) (hx:z.re∈Icc δ T) (hy:z.im∈Icc (-T) T) : DifferentiableAt ℂ G z := by
    have dw:=hol z (δp.trans_le hx.1) (by linarith [hx.2]) (by linarith [abs_le.mpr hy])
    have nz:W z≠0:=norm_pos_iff.mp (zero_lt_one.trans (axes z.re z.im hx hy))
    dsimp [G];fun_prop
  have bound:=rectangle_norm_bound (show δ≤T by linarith) (show -T≤T by linarith) df vert horiz z₀
    (show T/4∈Icc δ T from ⟨δt.le,by linarith⟩) (show (0:ℝ)∈Icc (-T) T from ⟨by linarith,by linarith⟩)
  rw [eval] at bound
  have pole:0<‖W z₀‖:=zero_lt_one.trans (axes (T/4) 0 ⟨δt.le,by linarith⟩ ⟨by linarith,by linarith⟩)
  have ub:Real.exp (s*((T/4-T)^2-0^2-T^2/4))≤‖W z₀‖:=(div_le_one pole).mp bound
  have valAt:(T/4-T)^2-0^2-T^2/4=b:=by dsimp [b];ring
  rw [valAt,sd] at ub
  linarith [Real.add_one_le_exp (‖W z₀‖+1)]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.no_uniform_holomorphic_norm_on_open_edge

