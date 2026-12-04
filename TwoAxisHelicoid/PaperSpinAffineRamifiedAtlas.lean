import TwoAxisHelicoid.PaperSpinAffineRegularAtlas

set_option linter.style.haveILetI false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Function
open scoped Topology Manifold ContDiff

/-- The true ramified chart of the affine genus-g model. The coordinate is
y divided by the nonvanishing square root of the complementary factor. -/
def spinAffineRamifiedChart (S : Finset ℂ) (e : ℂ) (branch : e∈S) : SpinAffineChart S := by
  let u := spinBranchRamificationUnit S e
  let V := spinBranchAnalyticUnits u
  let X := fun w : ℂ=>e+w^2
  let forward := fun q : ℂ × ℂ=>q.2/u q.1
  let inv := fun w=>(⟨spinBranchRamificationParam S e w,spinBranchRamificationParam_on_curve S branch w⟩ : SpinAffineSheet S)
  have op : IsOpen V := spinBranchAnalyticUnits_open _
  have xc : Continuous X := by dsimp [X]; fun_prop
  have outer (q : SpinAffineSheet S) (hq : q.val.1∈V) : X (forward q.val)=q.val.1 := by
    have eq := q.property
    change q.val.2^2=spinBranchPolynomial S q.val.1 at eq
    have su := (spinBranchRamificationUnit_properties S e).2.2 q.val.1
    change u q.val.1^2=spinBranchPolynomial (S.erase e) q.val.1 at su
    rw [spinBranchPolynomial_factor S branch,←su] at eq
    change e+(q.val.2/u q.val.1)^2=q.val.1
    rw [div_pow,eq,mul_div_cancel_right₀ _ (pow_ne_zero 2 hq.2),add_sub_cancel]
  have left (q : SpinAffineSheet S) (hq : q.val.1∈V) : inv (forward q.val)=q := by
    apply Subtype.ext
    apply Prod.ext (outer q hq)
    change (q.val.2/u q.val.1)*u (X (forward q.val))=q.val.2
    rw [outer q hq,div_mul_cancel₀ _ hq.2]
  have right (w : ℂ) (hw : X w∈V) : forward (inv w).val=w :=
    mul_div_cancel_right₀ w hw.2
  have read (q : SpinAffineSheet S) (hq : q.val.1∈V) : AnalyticAt ℂ forward q.val := by
    have xh := (ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt q.val
    have yh := (ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt q.val
    exact yh.div (hq.1.comp (f:=Prod.fst) xh) hq.2
  have inverse (w : ℂ) (hw : X w∈V) : AnalyticAt ℂ (fun v=>(inv v).val) w := by
    have xh : AnalyticAt ℂ X w := by dsimp [X]; fun_prop
    exact xh.prod (analyticAt_id.mul (hw.1.comp xh))
  let d : OpenPartialHomeomorph (SpinAffineSheet S) ℂ :=
    { toFun := fun q=>forward q.val
      invFun := inv
      source := (fun q : SpinAffineSheet S=>q.val.1) ⁻¹' V
      target := X ⁻¹' V
      map_source' := fun q h=>by change X (forward q.val)∈V; rwa [outer q h]
      map_target' := fun _ h=>h
      left_inv' := left
      right_inv' := right
      open_source := op.preimage (continuous_fst.comp continuous_subtype_val)
      open_target := op.preimage xc
      continuousOn_toFun := fun q h=>((read q h).continuousAt.comp (f:=Subtype.val) continuous_subtype_val.continuousAt).continuousWithinAt
      continuousOn_invFun := fun w h=>tendsto_subtype_rng.mpr (inverse w h).continuousAt.continuousWithinAt }
  exact ⟨d,forward,fun _ _=>rfl,read,inverse⟩

theorem spinAffineRamifiedChart_center (S : Finset ℂ) (q : SpinAffineSheet S) (branch : q.val.1∈S) :
    q∈(spinAffineRamifiedChart S q.val.1 branch).chart.source :=
  ⟨(spinBranchRamificationUnit_properties S q.val.1).1,(spinBranchRamificationUnit_properties S q.val.1).2.1⟩

@[instance_reducible] def spinAffineComplexAtlas (S : Finset ℂ) : ChartedSpace ℂ (SpinAffineSheet S) := by
  classical
  let pick (q : SpinAffineSheet S) := if h : q.val.1∈S then spinAffineRamifiedChart S q.val.1 h
    else spinAffineRegularChart S q.val.1 q.val.2 h q.property
  exact { atlas := Set.range (fun B : SpinAffineChart S=>B.chart)
          chartAt := fun q=>(pick q).chart
          mem_chart_source := by
            intro q
            by_cases h : q.val.1∈S
            · simpa only [pick,dite_eq_left h] using spinAffineRamifiedChart_center S q h
            · simpa only [pick,dite_eq_right h] using spinAffineRegularChart_center S q h
          chart_mem_atlas := fun q=>⟨pick q,rfl⟩ }

/-- The actual closed affine double cover with its analytic charted space
is a one-dimensional complex manifold. -/
theorem spinAffineComplexAtlas_isManifold (S : Finset ℂ) :
    letI := spinAffineComplexAtlas S
    IsManifold 𝓘(ℂ) ω (SpinAffineSheet S) := by
  letI := spinAffineComplexAtlas S
  apply isManifold_of_contDiffOn
  rintro e d ⟨E,rfl⟩ ⟨D,rfl⟩ z hz
  have h : z∈(E.chart.symm.trans D.chart).source := hz.1
  change ContDiffWithinAt ℂ ω (E.chart.symm.trans D.chart) _ z
  apply ContDiffAt.contDiffWithinAt
  apply ((D.read_hol (E.chart.symm z) h.2).comp (f:=fun w=> (E.chart.symm w).val) (E.inverse_hol _ h.1)).contDiffAt.congr_of_eventuallyEq
  filter_upwards [(E.chart.symm.trans D.chart).open_source.mem_nhds h] with w hw
  exact D.reads _ hw.2

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinAffineRamifiedChart
#print axioms TwoAxisHelicoid.Paper.spinAffineComplexAtlas_isManifold

