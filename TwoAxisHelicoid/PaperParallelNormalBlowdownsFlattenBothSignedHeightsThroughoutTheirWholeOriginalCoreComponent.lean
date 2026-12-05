import TwoAxisHelicoid.PaperClippedHeightsCollapseOnConnectedMaterialBallComponentsAlongEveryFilterWithParallelOuterNormalLines
import TwoAxisHelicoid.PaperParallelRegularBlowdownPlaquesControlAllMaterialNormalLinesOnEveryCompactSubsetOfTheirRegion
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace

/-- If just the normal lines flatten on compact sets off the collapsed origin, the
material component containing any fixed original point stays at height zero throughout
any fixed observation ball. Other material components may occur at different heights. -/
theorem parallel_normal_lines_on_punctured_compacts_flatten_the_entire_original_core_component
    {ι:Type*}(f:Filter ι)(s:PaperSurface)(p:s.carrier){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    (a:ι→ℝ)(ap:∀i,0<a i)(shrinks:Tendsto a f (𝓝 0)){n:E3}(unit:‖n‖=1):
    let X:=coordinateToEuclidean ∘ s.position
    (∀K:Set E3,IsCompact K→(0:E3)∉K→∀η>0,∀ᶠ i in f,∀q:s.carrier,a i • X q∈K→
       ‖N (X q)-n‖<η ∨ ‖N (X q)+n‖<η)→
    ∀A ε:ℝ,0<ε→∀ᶠ i in f,∀q:s.carrier,let Y:=fun w=>a i • X w
      q∈connectedComponentIn (Y ⁻¹' ball 0 A) p→|inner ℝ (Y q) n|<ε:=by
  intro X all A ε ep
  let c:=2/ε
  have cp:0<c:=div_pos (by norm_num) ep
  have ce:c*ε=2:=div_mul_cancel₀ _ ep.ne'
  let b:=fun i=>c*a i
  have bp(i):0<b i:=mul_pos cp (ap i)
  have scale(i)(q:s.carrier):b i • X q=c • (a i • X q):=(smul_smul ..).symm
  have one(v:E3)(vu:‖v‖=1)(sg:v=n ∨ v= -n):∀ᶠ i in f,∀q:s.carrier,
      q∈connectedComponentIn ((fun w=>a i • X w) ⁻¹' ball 0 A) p→inner ℝ (a i • X q) v<ε:=by
    have outside(B η:ℝ)(_B:0<B)(hp:0<η):∀ᶠ i in f,∀q:s.carrier,‖b i • X q‖≤B→
        1≤ inner ℝ (b i • X q) v→‖N (X q)-v‖<η ∨ ‖N (X q)+v‖<η:=by
      let T:Set E3:=closedBall 0 B ∩ {z|1≤ inner ℝ z v}
      let e:E3≃ₜE3:=Homeomorph.smulOfNeZero c cp.ne'
      let K:Set E3:=(e:E3→E3) ⁻¹' T
      have ct:IsCompact T:=(isCompact_closedBall _ _).inter_right (isClosed_le continuous_const (continuous_id.inner continuous_const))
      have ck:IsCompact K:=e.isProperMap.isCompact_preimage ct
      have away:(0:E3)∉K:=by
        intro h
        have u:1≤ inner ℝ (c • (0:E3)) v:=h.2
        norm_num at u
      filter_upwards [all K ck away η hp] with i h q bd upper
      have hit:a i • X q∈K:=by
        change c • (a i • X q)∈T
        rw [←scale]
        exact ⟨mem_closedBall_zero_iff.mpr bd,upper⟩
      rcases sg with rfl|rfl
      · exact h q hit
      · simpa [sub_neg_eq_add,sub_eq_add_neg,or_comm] using h q hit
    have clip:=outer_gauss_collapses_clipped_heights_of_original_ball_components_along_the_given_filter f s normal b bp vu outside (c*A) (1/2) (by norm_num)
    have bz:Tendsto b f (𝓝 0):=by simpa [b] using shrinks.const_mul c
    have vanish:Tendsto (fun i=>inner ℝ (b i • X p) v) f (𝓝 0):=by
      simpa only [zero_smul,inner_zero_left] using ((bz.smul_const (X p)).inner (𝕜:=ℝ) (tendsto_const_nhds (x:=v)))
    filter_upwards [clip,vanish.eventually_lt_const zero_lt_one] with i row small q hq
    have pre:(fun w=>b i • X w) ⁻¹' ball 0 (c*A)=(fun w=>a i • X w) ⁻¹' ball 0 A:=by
      ext w
      simp only [mem_preimage,mem_ball_zero_iff,scale,norm_smul,Real.norm_of_nonneg cp.le,mul_lt_mul_iff_right₀ cp]
    have hr:=row p q (pre.symm ▸ hq)
    change |max (inner ℝ (b i • X q) v) 1 - max (inner ℝ (b i • X p) v) 1|<1/2 at hr
    rw [max_eq_right small.le] at hr
    have h:=le_max_left (inner ℝ (b i • X q) v) 1
    rw [scale,real_inner_smul_left] at h
    rw [scale,real_inner_smul_left] at hr
    apply (mul_lt_mul_iff_right₀ cp).mp
    linarith only [h,(abs_lt.mp hr).2,ce]
  filter_upwards [one n unit (Or.inl rfl),one (-n) (by simpa using unit) (Or.inr rfl)] with i pos neg q Y hq
  have lower:=neg q hq
  rw [inner_neg_right] at lower
  exact abs_lt.mpr ⟨by linarith only [lower],pos q hq⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.parallel_normal_lines_on_punctured_compacts_flatten_the_entire_original_core_component
