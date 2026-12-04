import TwoAxisHelicoid.PaperPhysicalPositionIntrinsicBound
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric
open scoped Topology ContDiff RealInnerProductSpace

/-- A differentiable barrier which is strictly positive on a fixed intrinsic
tube precludes any limiting tangent tilt there whenever a tilt yields an
actual negatively displaced point at intrinsic cost proportional to radius. -/
theorem one_sided_barrier_tangent_components_vanish
    {M:Type*} [PseudoMetricSpace M] (X:M→E3) (lip:LipschitzWith 1 X)
    (u:ℕ→M) (V:ℕ→Set E3) (symmetric:∀ n v,v∈V n → -v∈V n)
    (b:E3) (cv:Tendsto (X ∘ u) atTop (𝓝 b)) (G:E3→ℝ) (D:E3→L[ℝ]ℝ)
    (G0:G b=0) (diff:HasFDerivAt G D b)
    (side:∃ d:ℝ,0<d ∧ ∀ᶠ n in atTop,∀ q,dist (u n) q<d → 0<G (X q))
    (cross:∀ τ:ℝ,0<τ → ∃ L:ℝ,0<L ∧ ∀ᶠ n in atTop,
      ∀ f:E3→L[ℝ]ℝ,‖f‖≤1 → (∃ v∈V n,f v≤ -τ) →
        ∃ q,dist (u n) q≤L*dist (X (u n)) b ∧ f (X q-b)≤ -dist (X (u n)) b) :
    ∀ ε:ℝ,0<ε → ∀ᶠ n in atTop,∀ v∈V n,|D v|<ε := by
  intro ε ep
  let A:=1+‖D‖
  have ap:0<A:=by dsimp [A];positivity
  have a1:(1:ℝ)≤A:=by dsimp [A];linarith [norm_nonneg D]
  let f:E3→L[ℝ]ℝ:=A⁻¹ • D
  have fn:‖f‖≤1:=by
    rw [show ‖f‖=‖A⁻¹‖*‖D‖ by exact norm_smul _ _,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ap),←div_eq_inv_mul]
    exact (div_le_one ap).2 (by dsimp [A];linarith)
  obtain ⟨L,lp,hit⟩:=cross (ε/A) (div_pos ep ap)
  obtain ⟨d,dp,ss⟩:=side
  let C:=1/(2*(L+1))
  have cp:0<C:=div_pos zero_lt_one (by positivity)
  have tay:∀ᶠ y in 𝓝 b,|G y-D (y-b)|≤C*dist y b:=by
    simpa only [G0,sub_zero,Real.norm_eq_abs,dist_eq_norm] using diff.isLittleO.bound cp
  obtain ⟨t,tp,estimate⟩:=Metric.mem_nhds_iff.mp tay
  have rad:Tendsto (fun n=>dist (X (u n)) b) atTop (𝓝 0):=tendsto_iff_dist_tendsto_zero.mp cv
  have ltL:∀ᶠ n in atTop,L*dist (X (u n)) b<d:=by
    exact ((tendsto_const_nhds.mul rad : Tendsto (fun n=>L*dist (X (u n)) b) atTop (𝓝 (L*0)))).eventually (Iio_mem_nhds (by simpa only [mul_zero] using dp))
  have ltT:∀ᶠ n in atTop,(L+1)*dist (X (u n)) b<t:=by
    exact ((tendsto_const_nhds.mul rad : Tendsto (fun n=>(L+1)*dist (X (u n)) b) atTop (𝓝 ((L+1)*0)))).eventually (Iio_mem_nhds (by simpa only [mul_zero] using tp))
  filter_upwards [hit,ss,ltL,ltT] with n crossN sign cost small
  have lower (v:E3) (hv:v∈V n): -ε<D v:=by
    by_contra! neg
    have fv:f v≤ -(ε/A):=by
      change A⁻¹*(D v)≤_
      rw [←div_eq_inv_mul,←neg_div]
      exact div_le_div_of_nonneg_right neg ap.le
    obtain ⟨y,disty,deep⟩:=crossN f fn ⟨v,hv,fv⟩
    let r:=dist (X (u n)) b
    have yn:dist (X y) b≤(L+1)*r:=by
      have bd:dist (X y) (X (u n))≤dist (u n) y:=by simpa only [NNReal.coe_one,one_mul,dist_comm y (u n)] using lip.dist_le_mul y (u n)
      linarith [dist_triangle (X y) (X (u n)) b]
    have Taylor:=estimate (show X y∈ball b t from yn.trans_lt small)
    have gy:=sign y (disty.trans_lt cost)
    change A⁻¹*D (X y-b)≤ -r at deep
    rw [←div_eq_inv_mul,div_le_iff₀ ap] at deep
    have hC:C*((L+1)*r)=r/2:=by dsimp [C];field_simp
    have remainder:=((le_abs_self (G (X y)-D (X y-b))).trans Taylor).trans ((mul_le_mul_of_nonneg_left yn cp.le).trans_eq hC)
    nlinarith [mul_le_mul_of_nonneg_right a1 (dist_nonneg (x:=X (u n)) (y:=b)),show 0≤r from dist_nonneg]
  intro v hv
  exact abs_lt.mpr ⟨lower v hv,by have h:=lower (-v) (symmetric n v hv);rw [map_neg] at h;linarith⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.one_sided_barrier_tangent_components_vanish
