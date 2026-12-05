import TwoAxisHelicoid.PaperFirstMergerWindowsForBothSpecifiedOriginalComponents
import TwoAxisHelicoid.PaperFirstMergerBlowdownCarriesTrueNormalizedMarks
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Metric
open scoped Topology NNReal

/-- The entire real window has small diameter, as witnessed by its original
material paths. -/
theorem FirstMergerTwoArmWindow.diameter_bound {S:Type*}[TopologicalSpace S]{p q:S}{Y:S→E3}{b t:ℝ}{ε:ℝ≥0}
    (W:FirstMergerTwoArmWindow p q Y b t ε){u v:S}(uw:u∈W.window)(vw:v∈W.window):dist (Y u) (Y v)≤(ε:ℝ):=by
  obtain ⟨γ,_,left,right,_,short⟩:=W.short u uw v vw
  have bound:=short.dist_le_mul (0:unitInterval) 1
  have gap:dist (0:unitInterval) 1=1:=by change |(0:ℝ)-1|=1;norm_num
  simpa only [comp_apply,left,right,gap,mul_one] using bound

/-- The two marked components and their common small material window persist
on the same ultrafilter used for the raw analytic surface. -/
theorem FirstMergerRawBlowdown.persistent_two_arm_windows
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a):
    let Y:=fun (i:ℕ)(q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    ∃(ε:ℕ→ℝ≥0)(H:ℕ→Set s.carrier)(edge left right:ℕ→s.carrier),
      Tendsto (fun i=>(ε i:ℝ)) atTop (𝓝 0) ∧ (∀i,0<(ε i:ℝ) ∧ (ε i:ℝ)≤1) ∧
      ∀ᶠ i in (D.l:Filter ℕ),∃W:FirstMergerTwoArmWindow core (D.marks.point i) (Y i) (1-(ε i:ℝ)) (1+(ε i:ℝ)) (ε i),
        H i=W.domain ∧ edge i=W.edge ∧ left i=W.left ∧ right i=W.right:=by
  classical
  intro Y
  let d:=fun i:ℕ=>1/((i:ℝ)+1)
  have dt:Tendsto d atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  have dp(i:ℕ):0<d i:=by dsimp [d];positivity
  let ε:=fun i=>(⟨d i,(dp i).le⟩:ℝ≥0)
  let T:=fun i=>FirstMergerTwoArmWindow core (D.marks.point i) (Y i) (1-d i) (1+d i) (ε i)
  let w(i:ℕ):Option (T i):=if h:Nonempty (T i) then some (Classical.choice h) else none
  let get:=fun (i:ℕ)(f:T i→s.carrier)=>((w i).map f).getD core
  let H:=fun i=>((w i).map FirstMergerTwoArmWindow.domain).getD ∅
  refine ⟨ε,H,fun i=>get i FirstMergerTwoArmWindow.edge,fun i=>get i FirstMergerTwoArmWindow.left,
    fun i=>get i FirstMergerTwoArmWindow.right,dt,fun i=>⟨dp i,?_⟩,?_⟩
  · change 1/((i:ℝ)+1)≤1
    rw [div_le_iff₀ (by positivity)]
    simp
  have coreLim:Tendsto (fun i=>‖Y i core‖) atTop (𝓝 0):=by
    simpa only [zero_smul,norm_zero] using (D.marks.shrinks.smul_const (coordinateToEuclidean (s.position core))).norm
  have seedLim:Tendsto (fun i=>‖Y i (D.marks.point i)‖) atTop (𝓝 0):=by simpa only [norm_zero] using D.marks.collapsed.norm
  have threshold:Tendsto (fun i=>1-d i) atTop (𝓝 1):=by simpa only [sub_zero] using (tendsto_const_nhds (x:=(1:ℝ))).sub dt
  have ends:∀ᶠ i in (D.l:Filter ℕ),‖Y i core‖<1-d i ∧ ‖Y i (D.marks.point i)‖<1-d i:=by
    apply D.finer
    filter_upwards [coreLim.eventually_lt_const (by norm_num:0<(1/2:ℝ)),seedLim.eventually_lt_const (by norm_num:0<(1/2:ℝ)),
      threshold.eventually (lt_mem_nhds (by norm_num:(1/2:ℝ)<1))] with i c q t
    exact ⟨c.trans t,q.trans t⟩
  filter_upwards [ends] with i ⟨ci,si⟩
  have non:Nonempty (T i):=D.marks.two_specified_arms_reach_one_arbitrarily_small_window i
    (show 1-d i≤1 by linarith [dp i]) (show 1<1+d i by linarith [dp i]) (ε i) (dp i) ci si
  refine ⟨Classical.choice non,?_⟩
  have chosen:w i=some (Classical.choice non):=by dsimp only [w];rw [dite_eq_left non]
  change ((w i).map FirstMergerTwoArmWindow.domain).getD ∅ = _ ∧ ((w i).map FirstMergerTwoArmWindow.edge).getD core = _ ∧
    ((w i).map FirstMergerTwoArmWindow.left).getD core = _ ∧ ((w i).map FirstMergerTwoArmWindow.right).getD core = _
  rw [chosen]
  exact ⟨rfl,rfl,rfl,rfl⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.FirstMergerTwoArmWindow.diameter_bound
#print axioms TwoAxisHelicoid.Paper.FirstMergerRawBlowdown.persistent_two_arm_windows
