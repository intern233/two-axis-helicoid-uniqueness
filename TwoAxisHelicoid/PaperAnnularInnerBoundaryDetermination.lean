import TwoAxisHelicoid.PaperRoundIdealCircleBoundaryContinuity
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Metric
open scoped Topology
/-- Full outer zero limits at all points of the compact circle imply
uniform smallness throughout a sufficiently narrow surrounding collar. -/
theorem round_inner_uniform_zero {f:ℂ→ℂ}{r:ℝ}
    (lim:∀p:RoundEndIdealCircle r,Tendsto f (𝓝[{z:ℂ|r<‖z‖}] (p:ℂ)) (𝓝 0))
    {ε:ℝ}(ep:0<ε):∃t>r,∀z:ℂ,r<‖z‖→‖z‖<t→ ‖f z‖≤ε:=by
  by_contra! bad
  let d(n:ℕ):ℝ:=1/((n:ℝ)+1)
  have dp(n:ℕ):0<d n:=by dsimp [d];positivity
  choose z hyp using fun n:ℕ=>bad (r+d n) (by linarith [dp n])
  have cap(n:ℕ):z n∈closedBall (0:ℂ) (r+1):=by
    apply mem_closedBall_zero_iff.mpr
    have less:d n≤1:=by dsimp [d];apply (div_le_one (by positivity)).mpr;linarith [Nat.cast_nonneg (α:=ℝ) n]
    linarith [(hyp n).2.1]
  obtain ⟨p,_,j,mono,con⟩:=(isCompact_closedBall (0:ℂ) (r+1)).tendsto_subseq cap
  have small:Tendsto d atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  have allNorm:Tendsto (fun n=>‖z n‖) atTop (𝓝 r):=by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds _ (fun n=>(hyp n).1.le) (fun n=>(hyp n).2.1.le)
    simpa using (tendsto_const_nhds (x:=r)).add small
  have eq:‖p‖=r:=tendsto_nhds_unique con.norm (allNorm.comp mono.tendsto_atTop)
  have out:Tendsto (z ∘ j) atTop (𝓝[{v:ℂ|r<‖v‖}] p):=tendsto_nhdsWithin_iff.mpr ⟨con,.of_forall (fun k=>(hyp (j k)).1)⟩
  have vl: Tendsto (f ∘ z ∘ j) atTop (𝓝 (0:ℂ)):=(lim ⟨p,eq⟩).comp out
  have zero:Tendsto (fun k=>‖f (z (j k))‖) atTop (𝓝 0):=by simpa only [norm_zero,Function.comp_def] using vl.norm
  obtain ⟨k,h⟩:=(zero.eventually (gt_mem_nhds ep)).exists
  exact (not_lt_of_ge (hyp (j k)).2.2.le) h

/-- Exact vanishing on every point of one boundary circle determines
a holomorphic function on the actual entire annular collar. -/
theorem analytic_annular_inner_boundary_unique {f:ℂ→ℂ}{r b M:ℝ}
    (rp:0<r)(rb:r<b)
    (an:∀z:ℂ,r<‖z‖→‖z‖≤b→DifferentiableAt ℂ f z)
    (outer:∀z:ℂ,‖z‖=b→‖f z‖≤M)
    (lim:∀p:RoundEndIdealCircle r,Tendsto f (𝓝[{z:ℂ|r<‖z‖}] (p:ℂ)) (𝓝 0))
    {z:ℂ}(rz:r<‖z‖)(zb:‖z‖<b):f z=0:=by
  let B:=|M|+1
  have bp:0<B:=by dsimp [B];linarith [abs_nonneg M]
  have bn:0<b:=rp.trans rb
  have d(n:ℕ):‖f z‖ ≤ B*(‖z‖/b)^n:=by
    let h(w:ℂ):=f w*((b:ℂ)/w)^n
    have limH(p:RoundEndIdealCircle r):Tendsto h (𝓝[{w:ℂ|r<‖w‖}] (p:ℂ)) (𝓝 0):=by
      have nz:(p:ℂ)≠0:=norm_pos_iff.mp (by rw [p.property];exact rp)
      have c:ContinuousAt (fun w:ℂ=>((b:ℂ)/w)^n) (p:ℂ):=by fun_prop (disch:=assumption)
      simpa only [zero_mul] using (lim p).mul c.continuousWithinAt.tendsto
    obtain ⟨t,rt,thin⟩:=round_inner_uniform_zero limH bp
    let a:ℝ:=(r+min t ‖z‖)/2
    have ar:r<a:=by dsimp [a];linarith [lt_min rt rz]
    have az:a<‖z‖:=by dsimp [a];linarith [min_le_right t ‖z‖]
    have at':a<t:=by dsimp [a];linarith [min_le_left t ‖z‖]
    have cap:‖h z‖≤B:=annular_norm_le_from_two_circles (f:=h) (a:=a) (b:=b) (fun w low hi=>
      (an _ (ar.trans_le low) hi).mul (((differentiableAt_const _).div differentiableAt_id (norm_pos_iff.mp (rp.trans (ar.trans_le low)))).pow n))
      (fun w edge=>by
        rcases edge with eq|eq
        · exact thin w (eq ▸ ar) (eq ▸ at')
        · change ‖f w*((b:ℂ)/w)^n‖≤B
          rw [norm_mul,norm_pow,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos bn,eq,div_self bn.ne',one_pow,mul_one]
          exact (outer w eq).trans ((le_abs_self M).trans (by dsimp [B];linarith))) az.le zb.le
    change ‖f z*((b:ℂ)/z)^n‖≤B at cap
    rw [norm_mul,norm_pow,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos bn,←inv_div,inv_pow,←div_eq_mul_inv] at cap
    exact (div_le_iff₀ (pow_pos (div_pos (rp.trans rz) bn) n)).mp cap
  have rate:=tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (norm_nonneg z) bn.le) ((div_lt_one bn).mpr zb)
  have cv:Tendsto (fun n:ℕ=>B*(‖z‖/b)^n) atTop (𝓝 0):=by simpa using rate.const_mul B
  exact norm_eq_zero.mp (le_antisymm (ge_of_tendsto cv (.of_forall d)) (norm_nonneg _))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.analytic_annular_inner_boundary_unique

