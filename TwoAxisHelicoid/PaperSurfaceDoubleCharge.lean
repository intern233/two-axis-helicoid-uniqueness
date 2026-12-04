import TwoAxisHelicoid.PaperSurfaceChartRegularCircles
import TwoAxisHelicoid.PaperGeneralPositionPlaneCurves

/-! Smooth regular realization of the two-parameter planar perturbation in a chart
of an arbitrary Riemann surface. The curve varies only on the charge support. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Metric Bundle
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1700000
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def surfaceDoubleCharged (c : OpenPartialHomeomorph Y ℂ) (u : C(X,Y)) (ψ : C(X,ℂ))
    (p : ℂ × ℂ) (x : X) : Y :=
  surfaceChartBumped c u ψ (p.1 + ψ x*p.2) x

abbrev SurfaceDoubleChargeStays (c : OpenPartialHomeomorph Y ℂ) (u : C(X,Y)) (ψ : C(X,ℂ)) (p : ℂ × ℂ) :=
  ∀ x, u x∈c.source → c (u x)+ψ x*(p.1+ψ x*p.2)∈c.target

theorem surfaceDoubleCharged_coordinates {c : OpenPartialHomeomorph Y ℂ} {u : C(X,Y)} {ψ : C(X,ℂ)}
    {p : ℂ × ℂ} (keep : SurfaceDoubleChargeStays c u ψ p) {x : X} (mem : u x∈c.source) :
    c (surfaceDoubleCharged c u ψ p x) = c (u x)+ψ x*p.1+(ψ x)^2*p.2 := by
  classical
  unfold surfaceDoubleCharged surfaceChartBumped
  rw [ite_eq_left mem,c.right_inv (keep x mem)]
  ring

theorem surfaceDoubleCharged_source_iff {c : OpenPartialHomeomorph Y ℂ} {u : C(X,Y)} {ψ : C(X,ℂ)}
    {p : ℂ × ℂ} (keep : SurfaceDoubleChargeStays c u ψ p) (x : X) :
    surfaceDoubleCharged c u ψ p x∈c.source ↔ u x∈c.source := by
  classical
  unfold surfaceDoubleCharged surfaceChartBumped
  by_cases m : u x∈c.source
  · rw [ite_eq_left m]
    exact iff_of_true (c.map_target (keep x m)) m
  · simp only [ite_eq_right m]

theorem surfaceDoubleCharged_zero (c : OpenPartialHomeomorph Y ℂ) (u : C(X,Y)) (ψ : C(X,ℂ)) (x : X) :
    surfaceDoubleCharged c u ψ 0 x=u x := by
  change surfaceChartBumped c u ψ (0+ψ x*0) x=u x
  rw [mul_zero,add_zero,surfaceChartBumped_zero]

theorem surfaceDoubleCharged_eventually_stays {c : OpenPartialHomeomorph Y ℂ} {u : C(X,Y)} {ψ : C(X,ℂ)}
    (k : IsCompact (tsupport ψ)) (supp : tsupport ψ⊆u ⁻¹' c.source) :
    ∀ᶠ p : ℂ × ℂ in 𝓝 0, SurfaceDoubleChargeStays c u ψ p := by
  have near : ∀ᶠ p : ℂ × ℂ in 𝓝 0,∀ x∈tsupport ψ,c (u x)+ψ x*(p.1+ψ x*p.2)∈c.target := by
    apply k.eventually_forall_of_forall_eventually
    intro x hx
    have m := supp hx
    have cu : ContinuousAt (fun q : (ℂ × ℂ) × X=>u q.2) (0,x) := (u.continuous.comp continuous_snd).continuousAt
    have co : ContinuousAt (fun q : (ℂ × ℂ) × X=>c (u q.2)+ψ q.2*(q.1.1+ψ q.2*q.1.2)) (0,x) :=
      (ContinuousAt.comp (f:=fun q : (ℂ × ℂ) × X=>u q.2) (x:=(0,x)) (c.continuousAt m) cu).add (by fun_prop)
    apply co.eventually
    simpa using c.open_target.mem_nhds (c.map_source m)
  filter_upwards [near] with p h
  intro x m
  by_cases x0 : x∈tsupport ψ
  · exact h x x0
  · rw [image_eq_zero_of_notMem_tsupport x0,zero_mul,add_zero]
    exact c.map_source m

theorem surfaceDoubleCharged_joint_continuousAt {c : OpenPartialHomeomorph Y ℂ} {u : C(X,Y)} {ψ : C(X,ℂ)}
    (supp : tsupport ψ⊆u ⁻¹' c.source) {p : ℂ × ℂ} {x : X}
    (target : u x∈c.source → c (u x)+ψ x*(p.1+ψ x*p.2)∈c.target) :
    ContinuousAt (fun q : (ℂ × ℂ) × X=>surfaceDoubleCharged c u ψ q.1 q.2) (p,x) := by
  have h := surfaceChartBumped_joint_continuousAt supp (p.1+ψ x*p.2) x target
  have cp : Continuous (fun q : (ℂ × ℂ) × X=> (q.1.1+ψ q.2*q.1.2,q.2)) := by fun_prop
  exact ContinuousAt.comp (g:=fun q : ℂ × X=>surfaceChartBumped c u ψ q.1 q.2)
    (f:=fun q : (ℂ × ℂ) × X=> (q.1.1+ψ q.2*q.1.2,q.2)) h cp.continuousAt

theorem surfaceDoubleCharged_preserves_compact {c : OpenPartialHomeomorph Y ℂ} {u : C(X,Y)} {ψ : C(X,ℂ)}
    (supp : tsupport ψ⊆u ⁻¹' c.source) {K : Set X} (k : IsCompact K) {V : Set Y} (op : IsOpen V)
    (inside : MapsTo u K V) : ∀ᶠ p : ℂ × ℂ in 𝓝 0, MapsTo (surfaceDoubleCharged c u ψ p) K V := by
  apply k.eventually_forall_of_forall_eventually
  intro x hx
  have cp := surfaceDoubleCharged_joint_continuousAt (p:=(0:ℂ × ℂ)) (x:=x) supp (fun m=>by simpa using c.map_source m)
  exact cp.eventually (op.mem_nhds (by change surfaceDoubleCharged c u ψ 0 x∈V;rw [surfaceDoubleCharged_zero];exact inside hx))

theorem surfaceDoubleCharged_homotopy {c : OpenPartialHomeomorph Y ℂ} {u : C(X,Y)} {ψ : C(X,ℂ)}
    (supp : tsupport ψ⊆u ⁻¹' c.source) {p : ℂ × ℂ}
    (stays : ∀ r∈Icc (0:ℝ) 1, SurfaceDoubleChargeStays c u ψ (r • p)) :
    ∃ v : C(X,Y),(∀ x,v x=surfaceDoubleCharged c u ψ p x) ∧ ContinuousMap.Homotopic u v := by
  have cm : Continuous (fun q : unitInterval × X=>surfaceDoubleCharged c u ψ (q.1.val • p) q.2) := by
    rw [continuous_iff_continuousAt]
    intro q
    have h := surfaceDoubleCharged_joint_continuousAt supp (stays q.1 q.1.property q.2)
    have j : Continuous (fun q : unitInterval × X=> (q.1.val • p,q.2)) := by fun_prop
    exact ContinuousAt.comp (g:=fun q : (ℂ × ℂ) × X=>surfaceDoubleCharged c u ψ q.1 q.2)
      (f:=fun q : unitInterval × X=>(q.1.val • p,q.2)) h j.continuousAt
  let v : C(X,Y) := ⟨surfaceDoubleCharged c u ψ p,by
    have h := cm.comp (continuous_const.prodMk (continuous_id (X:=X)) : Continuous (fun x : X=>((1:unitInterval),x)))
    have h1 : ((1 : unitInterval) : ℝ) = 1 := rfl
    simpa only [Function.comp_def,h1,one_smul] using h⟩
  refine ⟨v,fun _=>rfl,⟨⟨⟨_,cm⟩,?_,?_⟩⟩⟩
  · intro x
    change surfaceDoubleCharged c u ψ ((0:ℝ) • p) x=u x
    rw [zero_smul,surfaceDoubleCharged_zero]
  · intro x
    change surfaceDoubleCharged c u ψ ((1:ℝ) • p) x=_
    rw [one_smul]
    rfl

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.surfaceDoubleCharged_homotopy
