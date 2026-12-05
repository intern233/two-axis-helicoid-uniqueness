import TwoAxisHelicoid.PaperNormalizedHarmonicFirstRadiusHasOneRadialMarkForBothOriginalComponents
import TwoAxisHelicoid.PaperTheTwoSpecifiedMergerArmsHaveOneCommonSpatialLimit
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Metric
open scoped Topology NNReal

/-- An actual material point lies in the two closures, and is itself a
high-curvature radial point in the original physical immersion. -/
def TrueRadialTwoArmMark (s:PaperSurface)(p q o:s.carrier)(H:Set s.carrier):Prop:=
  let X:=coordinateToEuclidean ∘ s.position
  o∈closure (connectedComponentIn H p) ∧ o∈closure (connectedComponentIn H q) ∧
  1/2<‖X o‖*surfaceCurvatureScale s.position o ∧
  ∀N:E3→E3,IsGeometricUnitNormalField s.image N→N (X o)=‖X o‖⁻¹ • X o ∨ N (X o)= -(‖X o‖⁻¹ • X o)

theorem FirstMergerRawBlowdown.persistent_common_radial_two_arm_windows
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a):
    let Y:=fun (i:ℕ)(q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    ∃(ε:ℕ→ℝ≥0)(H:ℕ→Set s.carrier)(edge left right:ℕ→s.carrier),
      Tendsto (fun i=>(ε i:ℝ)) atTop (𝓝 0) ∧ (∀i,0<(ε i:ℝ) ∧ (ε i:ℝ)≤1) ∧
      ∀ᶠ i in (D.l:Filter ℕ),∃W:FirstMergerTwoArmWindow core (D.marks.point i) (Y i) (1-(ε i:ℝ)) (1+(ε i:ℝ)) (ε i),
        H i=W.domain ∧ edge i=W.edge ∧ left i=W.left ∧ right i=W.right ∧ TrueRadialTwoArmMark s core (D.marks.point i) (edge i) (H i):=by
  classical
  intro Y
  let d:=fun i:ℕ=>1/((i:ℝ)+1)
  have dt:Tendsto d atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  have dp(i:ℕ):0<d i:=by dsimp [d];positivity
  let ε:=fun i=>(⟨d i,(dp i).le⟩:ℝ≥0)
  let T:=fun i=>{W:FirstMergerTwoArmWindow core (D.marks.point i) (Y i) (1-d i) (1+d i) (ε i) // TrueRadialTwoArmMark s core (D.marks.point i) W.edge W.domain}
  let w(i:ℕ):Option (T i):=if h:Nonempty (T i) then some (Classical.choice h) else none
  let get:=fun (i:ℕ)(f:T i→s.carrier)=>((w i).map f).getD core
  let H:=fun i=>((w i).map (fun r=>r.val.domain)).getD ∅
  refine ⟨ε,H,fun i=>get i (fun r=>r.val.edge),fun i=>get i (fun r=>r.val.left),
    fun i=>get i (fun r=>r.val.right),dt,fun i=>⟨dp i,?_⟩,?_⟩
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
  have low:d i≤1:=by change 1/((i:ℝ)+1)≤1;rw [div_le_iff₀ (by positivity)];simp
  obtain ⟨W,wr⟩:=D.marks.simultaneous_true_radial_contact_for_both_designated_arms i (dp i) low (ε i) (dp i) ci si
  have non:Nonempty (T i):=⟨⟨W,wr⟩⟩
  let w0:=Classical.choice non
  refine ⟨w0.val,?_⟩
  have chosen:w i=some w0:=by dsimp only [w,w0];rw [dite_eq_left non]
  simp only [get,H,chosen,Option.map_some,Option.getD_some,true_and]
  exact w0.property
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.FirstMergerRawBlowdown.persistent_common_radial_two_arm_windows

