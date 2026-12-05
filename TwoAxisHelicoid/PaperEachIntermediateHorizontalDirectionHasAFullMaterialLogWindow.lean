import TwoAxisHelicoid.PaperActualLogMultigraphChartsAreOpenAndSeparateTheirHorizontalBoundaries
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex Matrix
open scoped Topology ContDiff Manifold

/-- Every horizontal point on an intermediate circle of a graph with at
least two turns admits a full centered quarter-unit log disk in the graph.
Its projected radius varies by less than a factor of two. -/
theorem every_intermediate_horizontal_point_has_an_interior_log_quarter_disk
    {ℓ L α:ℝ}{N:ℕ}(lp:0<ℓ)(turns:2≤N)(ζ:ℂ)(inside:ℓ≤‖ζ‖)(outside:2*‖ζ‖<L):
    ∃t:ℂ,exp t=ζ ∧ t.re=Real.log ‖ζ‖ ∧
      closedBall t (1/4)⊆almostFlatLogRegion (ℓ/4) L α N ∧
      ∀v∈closedBall t (1/4),‖ζ‖/2≤Real.exp v.re:=by
  have zp:0<‖ζ‖:=lp.trans_le inside
  have nz:=norm_pos_iff.mp zp
  let b:=Complex.log ζ
  let x:=(α+1-b.im)/(2*Real.pi)
  let k:ℤ:=Int.floor x+1
  let t:=b+(k:ℂ)*(2*Real.pi*I)
  have proj:exp t=ζ:= (Complex.exp_eq_exp_iff_exists_int.mpr ⟨k,rfl⟩).trans (Complex.exp_log nz)
  have re:t.re=Real.log ‖ζ‖:=by simp [t,b,Complex.log_re]
  have im:t.im=b.im+(k:ℝ)*(2*Real.pi):=by simp [t]
  have kreal:(k:ℝ)=(Int.floor x:ℝ)+1:=by simp [k]
  have low:x<(k:ℝ):=kreal ▸ Int.lt_floor_add_one x
  have high:(k:ℝ)-1≤x:=by rw [kreal,add_sub_cancel_right];exact Int.floor_le x
  have πp:0<2*Real.pi:=by positivity
  have lθ:α+1<t.im:=by rw [im];have h:=(div_lt_iff₀ πp).mp low;linarith
  have hθ:t.im≤α+1+2*Real.pi:=by rw [im];have h:=(le_div_iff₀ πp).mp high;linarith
  have expbound:Real.exp (1/4)<2:=by
    have h:=Real.abs_exp_sub_one_le (x:=1/4) (by norm_num)
    norm_num at h
    linarith [(abs_le.mp h).2]
  have n2:(2:ℝ)≤(N:ℝ):=by exact_mod_cast turns
  have angle:2*Real.pi*(N:ℝ)≥4*Real.pi:=by nlinarith [mul_le_mul_of_nonneg_left n2 πp.le]
  have window(v:ℂ)(hv:v∈closedBall t (1/4)):
      ‖ζ‖/2<Real.exp v.re ∧ Real.exp v.re<2*‖ζ‖ ∧ α<v.im ∧ v.im<α+2*Real.pi*(N:ℝ):=by
    have bd:‖v-t‖≤1/4:=by simpa [dist_eq_norm] using mem_closedBall.mp hv
    have realdiff:=abs_le.mp ((Complex.abs_re_le_norm (v-t)).trans bd)
    have imdiff:=abs_le.mp ((Complex.abs_im_le_norm (v-t)).trans bd)
    simp only [sub_re,sub_im] at realdiff imdiff
    have le:Real.exp v.re≤‖ζ‖*Real.exp (1/4):=by
      rw [←Real.exp_log zp,←re,←Real.exp_add];exact Real.exp_le_exp.mpr (by linarith [realdiff.2])
    have ge:‖ζ‖≤Real.exp v.re*Real.exp (1/4):=by
      rw [←Real.exp_log zp,←re,←Real.exp_add];exact Real.exp_le_exp.mpr (by linarith [realdiff.1])
    refine ⟨?_,by simpa only [mul_comm (2:ℝ) ‖ζ‖] using le.trans_lt (mul_lt_mul_of_pos_left expbound zp),by linarith [imdiff.1],?_⟩
    · linarith [ge.trans_lt (mul_lt_mul_of_pos_left expbound (Real.exp_pos v.re))]
    · linarith [imdiff.2,Real.pi_gt_three]
  refine ⟨t,proj,re,?_,fun v hv=>(window v hv).1.le⟩
  intro v hv
  obtain ⟨lo,hi,ang₁,ang₂⟩:=window v hv
  refine ⟨?_,?_,ang₁,ang₂⟩
  · rw [Real.log_lt_iff_lt_exp (by positivity)];linarith
  · exact (Real.lt_log_iff_exp_lt (by linarith:0<L)).mpr (hi.trans outside)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_intermediate_horizontal_point_has_an_interior_log_quarter_disk

