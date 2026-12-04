import TwoAxisHelicoid.PaperGlueRadialTimeStrips
import TwoAxisHelicoid.PaperContinuousRadialSheetStep

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Metric Filter Topology Function Complex
open scoped Topology

/-- A uniform family of low logarithmic disks extends throughout the
entire outward radial half-line. The height grows at most by the chosen
sublinear power, uniformly in all starting points. -/
theorem global_outward_flow_of_radial_unit_steps {M:Type*}[TopologicalSpace M][T2Space M]
    (P:M→ℂ)(h:M→ℝ)(hp:∀y,0<h y){θ β:ℝ}(bp:0<β)
    (F:C(unitInterval×{v:M|h v<θ*‖P v‖},M))
    (start:∀v:{u:M|h u<θ*‖P u‖},F (0,v)=v)
    (est:∀(v:{u:M|h u<θ*‖P u‖})(t:unitInterval),P (F (t,v))=Complex.exp (t:ℂ)*P v ∧
      h (F (t,v))≤Real.exp β*h v)
    (endpoint:∀v:{u:M|h u<θ*‖P u‖},h (F (1,v))<θ*‖P (F (1,v))‖):
    let V:={v:M|h v<θ*‖P v‖}
    ∃G:C(Ici (0:ℝ)×V,M),(∀v:V,G (⟨0,by simp⟩,v)=v) ∧ ∀(t:Ici (0:ℝ))(v:V),
      P (G (t,v))=Complex.exp ((t:ℝ):ℂ)*P v ∧ h (G (t,v))≤Real.exp (β*((t:ℝ)+1))*h v:=by
  let V:={v:M|h v<θ*‖P v‖}
  let f(v:V):V:=⟨F (1,v),endpoint v⟩
  have cf:Continuous f:=(F.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _
  let γ(n:ℕ):C(unitInterval×V,M):=⟨fun z=>F (z.1,f^[n] z.2),
    F.continuous.comp (continuous_fst.prodMk ((cf.iterate n).comp continuous_snd))⟩
  have seam(n:ℕ)(v:V):γ n (1,v)=γ (n+1) (0,v):=by
    change F (1,f^[n] v)=F (0,f^[n+1] v)
    rw [start,Function.iterate_succ_apply']
  obtain ⟨G,gg⟩:=glue_continuous_halfline_strips γ seam
  have projN(n:ℕ)(v:V):P (f^[n] v)=Complex.exp (n:ℂ)*P v:=by
    induction n with
    | zero=>simp
    | succ n ih=>
      rw [Function.iterate_succ_apply',Nat.cast_succ,Complex.exp_add]
      change P (F (1,f^[n] v))=_
      rw [(est _ 1).1,ih]
      change Complex.exp 1*(Complex.exp (n:ℂ)*P v)=_
      ring
  have estN(n:ℕ)(v:V):h (f^[n] v)≤Real.exp (β*(n:ℝ))*h v:=by
    induction n with
    | zero=>simp
    | succ n ih=>
      rw [Function.iterate_succ_apply']
      change h (F (1,f^[n] v))≤_
      apply (est _ 1).2.trans
      rw [Nat.cast_succ,mul_add,mul_one,Real.exp_add]
      exact (mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le).trans_eq (by ring)
  refine ⟨G,?_,?_⟩
  · intro v
    have out:=gg 0 0 v
    simpa [γ,start] using out
  · intro t v
    let n:=⌊(t:ℝ)⌋₊
    have lower:(n:ℝ)≤(t:ℝ):=Nat.floor_le t.2
    have upper:(t:ℝ)<(n:ℝ)+1:=Nat.lt_floor_add_one _
    let s:unitInterval:=⟨(t:ℝ)-n,sub_nonneg.mpr lower,by linarith⟩
    have ts:(n:ℝ)+(s:ℝ)=(t:ℝ):=by dsimp [s];ring
    have ev:G (t,v)=γ n (s,v):=by
      convert gg n s v using 2
      exact Prod.ext (Subtype.ext ts.symm) rfl
    rw [ev]
    change P (F (s,f^[n] v))=_ ∧ h (F (s,f^[n] v))≤_
    refine ⟨?_,(est _ s).2.trans ?_⟩
    · rw [(est _ s).1,projN,←ts,Complex.ofReal_add,Complex.ofReal_natCast,Complex.exp_add]
      ring
    · have first:=mul_le_mul_of_nonneg_left (estN n v) (Real.exp_pos β).le
      have se:Real.exp β*(Real.exp (β*(n:ℝ))*h v)=Real.exp (β*((n:ℝ)+1))*h v:=by
        rw [mul_add,mul_one,Real.exp_add];ring
      rw [se] at first
      exact first.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (by linarith : (n:ℝ)+1≤(t:ℝ)+1) bp.le)) (hp v).le)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.global_outward_flow_of_radial_unit_steps
