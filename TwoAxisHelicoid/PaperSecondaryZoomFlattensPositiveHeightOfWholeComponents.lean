import TwoAxisHelicoid.PaperAllBoundedAmbientComponentsHaveConstantOuterClippedHeight
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology RealInnerProductSpace

/-- Recenter the height cutoff from one to zero by a diagonal zoom-out.
At the new physical scales, the positive part of height becomes constant on
every bounded original component, uniformly in both its material marks. -/
theorem diagonal_zoom_of_clipped_component_heights
    {M:Type*}[TopologicalSpace M](X:M→E3)(n:E3)(a:ℕ→ℝ)(ap:∀i,0<a i)
    (sh:Tendsto a atTop (𝓝 0))
    (ctrl:∀A ε:ℝ,0<ε→∀ᶠ i:ℕ in atTop,∀p q:M,let Y:=fun w=>a i • X w
      q∈connectedComponentIn (Y ⁻¹' ball 0 A) p→
        |max (inner ℝ (Y q) n) 1-max (inner ℝ (Y p) n) 1|<ε)
    (extra:ℕ→ℕ→Prop)(event:∀k,∀ᶠ i in atTop,extra k i):
    ∃f:ℕ→ℕ,Tendsto f atTop atTop ∧ (∀k,extra k (f k)) ∧
      let b:=fun k:ℕ=>((k:ℝ)+1)⁻¹*a (f k)
      (∀k,0<b k) ∧ Tendsto b atTop (𝓝 0) ∧
      ∀A ε:ℝ,0<ε→∀ᶠ k:ℕ in atTop,∀p q:M,let Y:=fun w=>b k • X w
        q∈connectedComponentIn (Y ⁻¹' ball 0 A) p→
          |max (inner ℝ (Y q) n) 0-max (inner ℝ (Y p) n) 0|<ε:=by
  let t:=fun k:ℕ=>(k:ℝ)+1
  have tp(k:ℕ):0<t k:=by dsimp [t];positivity
  have tg:Tendsto t atTop atTop:=tendsto_atTop_mono (fun k=>show (k:ℝ)≤t k from le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have row(k:ℕ):∃i:ℕ,k ≤ i ∧ extra k i ∧ ∀p q:M,
      q∈connectedComponentIn ((fun w=>a i • X w) ⁻¹' ball 0 (t k*t k)) p→
      |max (inner ℝ (a i • X q) n) 1-max (inner ℝ (a i • X p) n) 1|<1:=by
    exact ((eventually_ge_atTop k).and ((event k).and (ctrl (t k*t k) 1 zero_lt_one))).exists
  choose f far ext bounds using row
  have fg:Tendsto f atTop atTop:=tendsto_atTop_mono far tendsto_id
  have inv:Tendsto (fun k=>(t k)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp tg
  refine ⟨f,fg,ext,(fun k=>mul_pos (inv_pos.mpr (tp k)) (ap _)),?_,?_⟩
  · simpa only [t,Function.comp_apply,zero_mul] using inv.mul (sh.comp fg)
  intro A ε ep
  filter_upwards [tg.eventually_ge_atTop A,tg.eventually_gt_atTop (3/ε)] with k size big p q Y qin
  let Z:=fun w=>a (f k) • X w
  have scale(w):Y w=(t k)⁻¹ • Z w:=by change (_*_) • _=_;rw [smul_smul]
  have scaledNorm(w):t k*‖Y w‖=‖Z w‖:=by rw [scale,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (tp k).le),←mul_assoc,mul_inv_cancel₀ (tp k).ne',one_mul]
  have sub:(Y ⁻¹' ball 0 A)⊆Z ⁻¹' ball 0 (t k*t k):=by
    intro w h
    apply mem_ball_zero_iff.mpr
    rw [←scaledNorm]
    exact mul_lt_mul_of_pos_left ((mem_ball_zero_iff.mp h).trans_le size) (tp k)
  have h:=bounds k p q (connectedComponentIn_mono p sub qin)
  let g:=fun w=>inner ℝ (Z w) n
  change |max (g q) 1-max (g p) 1|<1 at h
  have eq(w):max (inner ℝ (Y w) n) 0=(t k)⁻¹*max (g w) 0:=by
    rw [scale,real_inner_smul_left,mul_max_of_nonneg _ _ (inv_nonneg.mpr (tp k).le),mul_zero]
  rw [eq,eq,←mul_sub,abs_mul,abs_of_nonneg (inv_nonneg.mpr (tp k).le)]
  have gap(x:ℝ):max x 0≤ max x 1 ∧ max x 1≤ max x 0+1:=⟨max_le_max_left _ zero_le_one,
    max_le (by linarith only [le_max_left x 0]) (by linarith only [le_max_right x 0])⟩
  have bound:|max (g q) 0-max (g p) 0|<3:=abs_lt.mpr ⟨by linarith only [(abs_lt.mp h).1,(gap (g p)).1,(gap (g q)).2],
    by linarith only [(abs_lt.mp h).2,(gap (g q)).1,(gap (g p)).2]⟩
  have et:3<ε*t k:=by simpa only [mul_comm ε] using (div_lt_iff₀ ep).mp big
  calc
    _ < (t k)⁻¹*3:=mul_lt_mul_of_pos_left bound (inv_pos.mpr (tp k))
    _ < ε:=by rw [←div_eq_inv_mul];exact (div_lt_iff₀ (tp k)).mpr et
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.diagonal_zoom_of_clipped_component_heights
