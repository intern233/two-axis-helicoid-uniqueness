import TwoAxisHelicoid.PaperSecondaryZoomFlattensPositiveHeightOfWholeComponents
import TwoAxisHelicoid.PaperPhysicalApproximationUniformForCompactPlaneWindows
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology RealInnerProductSpace

/-- The diagonal zoom carries the marked detached sheet over every point
of the plane through the physical origin. Even a mark converging to zero
cannot be joined to the fixed core inside any fixed rescaled ball. -/
theorem zoom_detached_material_offset_plane_to_the_center
    {M:Type*}[TopologicalSpace M](X:M→E3)(core:M){n:E3}(un:‖n‖=1)(a:ℕ→ℝ)(ap:∀i,0<a i)
    (sh:Tendsto a atTop (𝓝 0))(V:ℕ→Set M)
    (miss:∀A:ℝ,∀ᶠ i:ℕ in atTop,∀q∈V i,q∉connectedComponentIn ((fun w=>a i • X w) ⁻¹' ball 0 A) core)
    (plane:∀x:E3,inner ℝ x n=1→∀r>0,∀ᶠ i in atTop,∃q∈V i,dist (a i • X q) x<r)
    (ctrl:∀A ε:ℝ,0<ε→∀ᶠ i:ℕ in atTop,∀p q:M,let Y:=fun w=>a i • X w
      q∈connectedComponentIn (Y ⁻¹' ball 0 A) p→
        |max (inner ℝ (Y q) n) 1-max (inner ℝ (Y p) n) 1|<ε):
    ∃b:ℕ→ℝ,(∀k,0<b k) ∧ Tendsto b atTop (𝓝 0) ∧
      (∀A ε:ℝ,0<ε→∀ᶠ k:ℕ in atTop,∀p q:M,let Y:=fun w=>b k • X w
        q∈connectedComponentIn (Y ⁻¹' ball 0 A) p→
          |max (inner ℝ (Y q) n) 0-max (inner ℝ (Y p) n) 0|<ε) ∧
      ∀x:E3,inner ℝ x n=0→∀A ρ:ℝ,0<ρ→∀ᶠ k:ℕ in atTop,let Y:=fun w=>b k • X w
        ∃q:M,dist (Y q) x<ρ ∧ q∉connectedComponentIn (Y ⁻¹' ball 0 A) core:=by
  let t:=fun k:ℕ=>(k:ℝ)+1
  have tp(k:ℕ):0<t k:=by dsimp [t];positivity
  have tg:Tendsto t atTop atTop:=tendsto_atTop_mono (fun k=>show (k:ℝ)≤t k from le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  let K:=fun k=>closedBall (0:E3) (t k*t k+1) ∩ {z|inner ℝ z n=1}
  have ck(k):IsCompact (K k):=(isCompact_closedBall _ _).inter_right (isClosed_eq (continuous_id.inner continuous_const) continuous_const)
  let extra:=fun k i=> (∀q∈V i,q∉connectedComponentIn ((fun w=>a i • X w) ⁻¹' ball 0 (t k*t k)) core) ∧
      ∀z∈K k,∃q∈V i,dist (a i • X q) z<1
  have event(k):∀ᶠ i in atTop,extra k i:=(miss (t k*t k)).and (compact_window_of_material_point_approximation
      (fun i q=>a i • X q) V (ck k) (fun z hz=>plane z hz.2) 1 zero_lt_one)
  obtain ⟨f,_,rows,bp,shr,collapse⟩:=diagonal_zoom_of_clipped_component_heights X n a ap sh ctrl extra event
  let b:=fun k=>(t k)⁻¹*a (f k)
  refine ⟨b,bp,shr,collapse,?_⟩
  intro x central A ρ rp
  filter_upwards [tg.eventually_ge_atTop A,tg.eventually_ge_atTop ‖x‖,tg.eventually_gt_atTop (2/ρ)] with k large size big Y
  let Z:=fun w=>a (f k) • X w
  let z:=(t k) • x+n
  have zin:z∈K k:=by
    refine ⟨mem_closedBall_zero_iff.mpr ?_,?_⟩
    · calc
        ‖z‖≤‖t k • x‖+‖n‖:=norm_add_le _ _
        _ ≤t k*t k+1:=by rw [un,norm_smul,Real.norm_of_nonneg (tp k).le];linarith only [mul_le_mul_of_nonneg_left size (tp k).le]
    · change inner ℝ (t k • x+n) n=1
      rw [inner_add_left,real_inner_smul_left,central,mul_zero,zero_add,real_inner_self_eq_norm_sq,un,one_pow]
  obtain ⟨q,inV,near⟩:=(rows k).2 z zin
  have scale(w):Y w=(t k)⁻¹ • Z w:=by change (_*_) • _=_;rw [smul_smul]
  have scaledNorm(w):t k*‖Y w‖=‖Z w‖:=by rw [scale,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (tp k).le),←mul_assoc,mul_inv_cancel₀ (tp k).ne',one_mul]
  have sub:(Y ⁻¹' ball 0 A)⊆Z ⁻¹' ball 0 (t k*t k):=by
    intro w hw
    apply mem_ball_zero_iff.mpr
    rw [←scaledNorm]
    exact mul_lt_mul_of_pos_left ((mem_ball_zero_iff.mp hw).trans_le large) (tp k)
  refine ⟨q,?_,fun mem=>(rows k).1 q inV (connectedComponentIn_mono core sub mem)⟩
  have tri:=dist_triangle (Z q) z (t k • x)
  have offset:dist z (t k • x)=1:=by simp only [z,dist_eq_norm,add_sub_cancel_left,un]
  have dist':dist (Z q) (t k • x)<2:=by rw [offset] at tri;linarith only [near,tri]
  have val:x=(t k)⁻¹ • (t k • x):=by rw [smul_smul,inv_mul_cancel₀ (tp k).ne',one_smul]
  rw [scale,val,dist_eq_norm,←smul_sub,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (tp k).le),←dist_eq_norm]
  apply (mul_lt_mul_of_pos_left dist' (inv_pos.mpr (tp k))).trans
  rw [←div_eq_inv_mul,div_lt_iff₀ (tp k)]
  simpa only [mul_comm ρ] using (div_lt_iff₀ rp).mp big
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.zoom_detached_material_offset_plane_to_the_center
