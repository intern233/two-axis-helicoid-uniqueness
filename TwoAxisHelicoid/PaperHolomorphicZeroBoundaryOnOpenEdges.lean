import TwoAxisHelicoid.PaperOpenSideHarmonicEscapeImpossible
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Function Metric Bornology
open scoped Topology ComplexOrder
private theorem rectangle_boundary_norm_bound_for_zero_edge {a b c d:ℝ} (ab:a≤b) (cd:c≤d) {G:ℂ→ℂ}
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

/-- A holomorphic function tending uniformly to zero along a straight
open boundary side vanishes along a nontrivial interior real interval.
Interior zeros require no special treatment. -/
theorem holomorphic_zero_on_an_open_edge_vanishes_on_an_interior_interval {W:ℂ→ℂ}{A:ℝ} (ap:0<A)
    (hol:∀z:ℂ,0<z.re→z.re<A→|z.im|<A→DifferentiableAt ℂ W z)
    (small:∀ε:ℝ,0<ε→∃d>0,∀z:ℂ,0<z.re→z.re<d→|z.im|≤A/2→‖W z‖<ε) :
    ∃T>0,T<A ∧ ∀t:ℝ,0<t → t<T → W (t:ℂ)=0 := by
  obtain ⟨d,dp,low⟩:=small 1 zero_lt_one
  let T:=min A d/4
  have tp:0<T:=by dsimp [T];positivity
  have ta:T<A/2:=by dsimp [T];linarith [min_le_left A d]
  have td:T<d:=by dsimp [T];linarith [min_le_right A d]
  refine ⟨T/4,by positivity,by linarith,?_⟩
  intro t tpos tcut
  let z₀:ℂ:=(t:ℂ)
  by_contra nz
  have np:0<‖W z₀‖:=norm_pos_iff.mpr nz
  let b:=(t-T)^2-T^2/4
  have bp:0<b:=by
    dsimp [b]
    nlinarith [mul_pos (show 0<T/2-t by linarith) (show 0<3*T/2-t by linarith)]
  let s:=(‖W z₀‖⁻¹+1)/b
  have sp:0<s:=by dsimp [s];positivity
  have sd:s*b=‖W z₀‖⁻¹+1:=div_mul_cancel₀ _ bp.ne'
  obtain ⟨h,hp,tiny⟩:=small (Real.exp (-(s*T^2))) (Real.exp_pos _)
  let δ:=min h t/2
  have δp:0<δ:=by dsimp [δ];positivity
  have δh:δ<h:=by dsimp [δ];linarith [min_le_left h t]
  have δt:δ<t:=by dsimp [δ];linarith [min_le_right h t]
  let G:=fun z:ℂ=>Complex.exp ((s:ℂ)*((z-(T:ℂ))^2-(T^2/4:ℝ)))*W z
  have eval (z:ℂ): ‖G z‖=Real.exp (s*((z.re-T)^2-z.im^2-T^2/4))*‖W z‖ := by
    simp [G,Complex.norm_exp,pow_two,Complex.mul_re,Complex.sub_re,Complex.sub_im]
  have axes (x y:ℝ) (hx:x∈Icc δ T) (hy:y∈Icc (-T) T) : ‖W ⟨x,y⟩‖<1 :=
    low _ (δp.trans_le hx.1) (hx.2.trans_lt td) ((abs_le.mpr hy).trans ta.le)
  have sq (x:ℝ) (hx:x∈Icc δ T) : (x-T)^2≤T^2 := by
    nlinarith [mul_nonneg (δp.trans_le hx.1).le (show 0≤2*T-x by linarith [hx.2])]
  have vert (x:ℝ) (hx:x∈({δ,T}:Set ℝ)) (y:ℝ) (hy:y∈Icc (-T) T):‖G ⟨x,y⟩‖≤1 := by
    rw [eval]
    rcases hx with hx|hx
    · subst x
      have lt:=tiny (⟨δ,y⟩:ℂ) δp δh ((abs_le.mpr hy).trans ta.le)
      have expBound : s*((δ-T)^2-y^2-T^2/4)≤s*T^2 :=
        mul_le_mul_of_nonneg_left (by nlinarith [sq δ ⟨le_rfl,by linarith⟩,sq_nonneg y,sq_nonneg T]) sp.le
      exact (mul_le_mul (Real.exp_le_exp.mpr expBound) lt.le (norm_nonneg _) (Real.exp_pos _).le).trans
        (by rw [←Real.exp_add,add_neg_cancel,Real.exp_zero])
    · change x=T at hx
      subst x
      have expBound : s*((T-T)^2-y^2-T^2/4)≤0 :=
        mul_nonpos_of_nonneg_of_nonpos sp.le (by nlinarith [sq_nonneg y,sq_nonneg T])
      simpa only [one_mul] using mul_le_mul (Real.exp_le_one_iff.mpr expBound) (axes T y ⟨by linarith,le_rfl⟩ hy).le
        (norm_nonneg _) zero_le_one
  have horiz (y:ℝ) (hy:y∈({-T,T}:Set ℝ)) (x:ℝ) (hx:x∈Icc δ T):‖G ⟨x,y⟩‖≤1 := by
    have hy':y=-T ∨ y=T:=hy
    have iy:y∈Icc (-T) T:=by rcases hy' with q|q <;> rw [q] <;> constructor <;> linarith
    have yy:y^2=T^2:=by
      rcases hy' with q|q
      · rw [q];ring
      · rw [q]
    rw [eval]
    have expBound : s*((x-T)^2-y^2-T^2/4)≤0 :=
      mul_nonpos_of_nonneg_of_nonpos sp.le (by nlinarith [sq x hx,sq_nonneg T])
    simpa only [one_mul] using mul_le_mul (Real.exp_le_one_iff.mpr expBound) (axes x y hx iy).le (norm_nonneg _) zero_le_one
  have df (z:ℂ) (hx:z.re∈Icc δ T) (hy:z.im∈Icc (-T) T) : DifferentiableAt ℂ G z := by
    have dw:=hol z (δp.trans_le hx.1) (by linarith [hx.2]) (by linarith [abs_le.mpr hy])
    dsimp [G];fun_prop
  have bd:=rectangle_boundary_norm_bound_for_zero_edge (show δ≤T by linarith) (show -T≤T by linarith) df vert horiz z₀
    (show t∈Icc δ T from ⟨δt.le,by linarith⟩) (show (0:ℝ)∈Icc (-T) T from ⟨by linarith,by linarith⟩)
  rw [eval] at bd
  change Real.exp (s*((t-T)^2-0^2-T^2/4))*‖W z₀‖≤1 at bd
  rw [zero_pow (by decide : 2 ≠ 0),sub_zero,show (t-T)^2-T^2/4=b from rfl,sd] at bd
  have key: Real.exp (‖W z₀‖⁻¹+1)≤‖W z₀‖⁻¹ := by simpa only [one_div] using (le_div_iff₀ np).2 bd
  linarith [Real.add_one_le_exp (‖W z₀‖⁻¹+1)]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.holomorphic_zero_on_an_open_edge_vanishes_on_an_interior_interval
