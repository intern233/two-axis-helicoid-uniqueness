import TwoAxisHelicoid.PaperBoundarySlopeOfPositiveDiskGap
import TwoAxisHelicoid.PaperCenteredPlaqueSmoothGap
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex
open scoped ContDiff NNReal

/-- On a true one-sided minimal graph disk meeting a central plaque, its
physical height gap has gradients of definite size along an interior sequence
heading to the center of the plaque. Both PDEs are used only inside the disk. -/
theorem RawSingularCenteredGraph.one_sided_touching_minimal_disk_forces_gap_gradients
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} {S L:Set E3} {A:BlowdownRegularAtlas s a l S L}
    {o:E3} {h:ℝ} (Q:RawSingularCenteredGraph A o h) (hp:0<h)
    {c:ℂ} {r:ℝ} (pr:0<r) (edge:(0:ℂ)∈sphere c r) (inc:ball c r⊆ball 0 (h/2))
    (J:ℂ→E3) {C:ℝ≥0} (lj:LipschitzOnWith C J (ball c r))
    (atJ:∀ z∈ball c r,Q.basePoint (J z)=z)
    (endpt:Tendsto (J ∘ diskRadialApproach c 0) atTop (𝓝 o))
    {σ:ℝ} (sg:σ=1 ∨ σ= -1) (side:∀ z∈ball c r,0<σ*Q.heightGap (J z))
    (graphs:∀ z∈ball c r,let u:=fun t=>Q.localCoordinates (J t) 2
      ContDiffAt ℝ ∞ u z ∧ MinimalGraphEquation u z) :
    ∃ η:ℝ,0<η ∧ ∃ z:ℕ→ℂ,(∀ n,z n∈ball c r) ∧ Tendsto z atTop (𝓝 0) ∧
      ∀ n,η<‖fderiv ℝ (Q.heightGap ∘ J) (z n)‖ := by
  let V:=ball c r
  let u:=fun t=>Q.localCoordinates (J t) 2
  let w:=fun t=>u t-Q.height t
  let f:=fun t=>σ*w t
  have eq : EqOn w (Q.heightGap ∘ J) V := by
    intro z hz
    change u z-Q.height z=Q.localCoordinates (J z) 2-Q.height (Q.basePoint (J z))
    rw [atJ z hz]
  have sabs : |σ|=1 := by rcases sg with rfl|rfl <;> norm_num
  obtain ⟨K,lc,hb⟩ := Q.central_height_compact_bounds hp
  let D:=‖Q.verticalCovector‖₊ * C
  have lu : LipschitzOnWith D u V := Q.vertical_coordinate_lipschitz.comp_lipschitzOnWith lj
  have lv : LipschitzOnWith K Q.height V := lc.mono inc
  have cA : 0 ≤ (D+K:ℝ≥0) := (D+K).2
  have grad {z:ℂ} (hz:z∈V) : ContDiffAt ℝ 2 w z :=
    ((graphs z hz).1.of_le (by simp)).sub (((Q.graphData z ((inc hz).trans (half_lt_self hp))).1).of_le (by simp))
  have lf : LipschitzOnWith (D+K) f V := by
    apply LipschitzOnWith.of_dist_le_mul
    intro z hz y hy
    have hu:=lu.dist_le_mul z hz y hy
    have hv:=lv.dist_le_mul z hz y hy
    change |σ*w z-σ*w y| ≤ ((D:ℝ)+(K:ℝ))*dist z y
    rw [←mul_sub,abs_mul,sabs,one_mul]
    change |(u z-Q.height z)-(u y-Q.height y)|≤_
    rw [show (u z-Q.height z)-(u y-Q.height y)=(u z-u y)-(Q.height z-Q.height y) by ring]
    exact (abs_sub _ _).trans (by rw [add_mul];exact add_le_add hu hv)
  have pos(z:ℂ)(hz:z∈V):0<f z:=by change 0<σ*w z;rw [eq hz];exact side z hz
  obtain ⟨k,t,kp,tp,lower⟩:=one_sided_open_minimal_graphs_dominate_radial_barrier pr (A:=((D+K:ℝ≥0):ℝ)) cA u Q.height σ lf pos (by
    intro z hz
    obtain ⟨su,mu⟩:=graphs z hz
    have vz : z∈ball (0:ℂ) h := (inc hz).trans (half_lt_self hp)
    obtain ⟨sv,mv⟩:=Q.graphData _ vz
    obtain ⟨h1,h2⟩:=hb _ (ball_subset_closedBall (inc hz))
    have dK : (D:ℝ) ≤ ((D+K:ℝ≥0):ℝ) := by simp
    have kD : (K:ℝ) ≤ ((D+K:ℝ≥0):ℝ) := by simp
    exact ⟨su.of_le (by simp),sv.of_le (by simp),mu,mv,
      (norm_fderiv_le_of_lipschitzOn ℝ (isOpen_ball.mem_nhds hz) lu).trans dK,h1.trans kD,h2.trans kD⟩)
  have cf : Tendsto (f ∘ diskRadialApproach c 0) atTop (𝓝 0) := by
    have target := (tendsto_const_nhds (x:=σ)).mul ((Q.smooth_center_gap hp).continuousAt.tendsto.comp endpt)
    have zero := (Q.center_gap_is_regular hp).1
    rw [zero,mul_zero] at target
    apply target.congr
    exact fun n => congrArg (fun v=>σ*v) (eq (diskRadialApproach_mem pr (sphere_subset_closedBall edge) n)).symm
  obtain ⟨η,ep,choose⟩:=open_disk_radial_barrier_forces_gradient pr kp tp edge f
    (fun z hz=>((grad hz).differentiableAt two_ne_zero).const_mul σ) cf lower
  choose z zin close big using fun n:ℕ=>choose (1/((n:ℝ)+1)) (by positivity)
  refine ⟨η,ep,z,zin,?_,?_⟩
  · exact tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _=>dist_nonneg) (fun n=>(close n).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  · intro n
    have der : fderiv ℝ f (z n)=σ • fderiv ℝ w (z n) :=
      (((grad (zin n)).differentiableAt two_ne_zero).hasFDerivAt.const_smul σ).fderiv
    have germ:=Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds (zin n)) eq
    have same : ‖fderiv ℝ f (z n)‖=‖fderiv ℝ (Q.heightGap ∘ J) (z n)‖ := by
      rw [der,norm_smul,Real.norm_eq_abs,sabs,one_mul,germ.fderiv_eq]
    exact (big n).trans_eq same
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.RawSingularCenteredGraph.one_sided_touching_minimal_disk_forces_gap_gradients
