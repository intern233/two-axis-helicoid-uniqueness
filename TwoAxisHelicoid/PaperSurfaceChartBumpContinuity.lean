import TwoAxisHelicoid.PaperRegularSurfaceCurveCollar
import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.Compactness.Compact

/-! Joint continuity, parameter-smallness and homotopy for compactly supported
perturbations of an actual continuous map in any surface coordinate chart. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Metric
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1000000

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def surfaceChartBumped (c : OpenPartialHomeomorph Y ℂ) (u : C(X,Y)) (ψ : C(X,ℂ)) (z : ℂ) (x : X) : Y := by
  classical
  exact if u x∈c.source then c.symm (c (u x)+ψ x*z) else u x

theorem surfaceChartBumped_at_zero_value {c : OpenPartialHomeomorph Y ℂ} {u : C(X,Y)} {ψ : C(X,ℂ)} {x : X}
    (z : ℂ) (h : ψ x=0) : surfaceChartBumped c u ψ z x=u x := by
  classical
  unfold surfaceChartBumped
  split_ifs with q
  · rw [h,zero_mul,add_zero,c.left_inv q]
  · rfl

theorem surfaceChartBumped_zero (c : OpenPartialHomeomorph Y ℂ) (u : C(X,Y)) (ψ : C(X,ℂ)) (x : X) :
    surfaceChartBumped c u ψ 0 x=u x := by
  classical
  unfold surfaceChartBumped
  split_ifs with q
  · rw [mul_zero,add_zero,c.left_inv q]
  · rfl

theorem surfaceChartBumped_source_iff {c : OpenPartialHomeomorph Y ℂ} {u : C(X,Y)} {ψ : C(X,ℂ)} {z : ℂ}
    (stays : ∀ x,u x∈c.source → c (u x)+ψ x*z∈c.target) (x : X) :
    surfaceChartBumped c u ψ z x∈c.source ↔ u x∈c.source := by
  classical
  unfold surfaceChartBumped
  split_ifs with q
  · exact ⟨fun _ => q, fun _ => c.map_target (stays x q)⟩
  · exact Iff.rfl

theorem surfaceChartBumped_coordinates {c : OpenPartialHomeomorph Y ℂ} {u : C(X,Y)} {ψ : C(X,ℂ)} {z : ℂ}
    (stays : ∀ x,u x∈c.source → c (u x)+ψ x*z∈c.target) {x : X} (q : u x∈c.source) :
    c (surfaceChartBumped c u ψ z x)=c (u x)+ψ x*z := by
  classical
  unfold surfaceChartBumped
  split_ifs
  exact c.right_inv (stays x q)

theorem surfaceChartBumped_joint_continuousAt {c : OpenPartialHomeomorph Y ℂ} {u : C(X,Y)} {ψ : C(X,ℂ)}
    (supp : tsupport ψ⊆u ⁻¹' c.source) (z : ℂ) (x : X)
    (target : u x∈c.source → c (u x)+ψ x*z∈c.target) :
    ContinuousAt (fun p : ℂ×X=>surfaceChartBumped c u ψ p.1 p.2) (z,x) := by
  classical
  have cu : ContinuousAt (fun p : ℂ×X=>u p.2) (z,x) := (u.continuous.comp continuous_snd).continuousAt
  by_cases q : u x∈c.source
  · have arg := (ContinuousAt.comp (g := c) (f := fun p : ℂ × X => u p.2) (c.continuousAt q) cu).add
      ((ψ.continuous.comp continuous_snd).continuousAt.mul continuous_fst.continuousAt)
    apply (ContinuousAt.comp (g := c.symm) (f := fun p : ℂ × X => c (u p.2) + ψ p.2 * p.1) (x := (z, x)) (c.symm.continuousAt (target q)) arg).congr_of_eventuallyEq
    filter_upwards [cu.eventually (c.open_source.mem_nhds q)] with p rp
    have rp' : u p.2 ∈ c.source := rp
    simp only [surfaceChartBumped, rp', ↓reduceIte, Function.comp_apply]
  · have ns : x∉tsupport ψ := fun hx=>q (supp hx)
    apply cu.congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt.eventually ((isClosed_tsupport ψ).isOpen_compl.mem_nhds ns)] with p hp
    exact surfaceChartBumped_at_zero_value _ (image_eq_zero_of_notMem_tsupport hp)

/-- A single parameter radius works throughout the curve, since the chart contains
the compact support. No global chart or uniform target margin is supplied. -/
theorem surfaceChartBumped_stays_in_target {c : OpenPartialHomeomorph Y ℂ} {u : C(X,Y)} {ψ : C(X,ℂ)}
    (k : IsCompact (tsupport ψ)) (supp : tsupport ψ⊆u ⁻¹' c.source) :
    ∀ᶠ z : ℂ in 𝓝 0,∀ x,u x∈c.source → c (u x)+ψ x*z∈c.target := by
  have near : ∀ᶠ z : ℂ in 𝓝 0,∀ x∈tsupport ψ,c (u x)+ψ x*z∈c.target := by
    apply k.eventually_forall_of_forall_eventually
    intro x hx
    have q := supp hx
    have cu : ContinuousAt (fun p : ℂ×X=>u p.2) (0,x) := (u.continuous.comp continuous_snd).continuousAt
    have arg := (ContinuousAt.comp (g := c) (f := fun p : ℂ × X => u p.2) (x := (0, x)) (c.continuousAt q) cu).add
      ((ψ.continuous.comp continuous_snd).continuousAt.mul continuous_fst.continuousAt)
    exact arg.eventually (c.open_target.mem_nhds (by simpa only [Pi.add_apply,Pi.mul_apply,Function.comp_apply,mul_zero,add_zero] using c.map_source q))
  filter_upwards [near] with z hz
  intro x q
  by_cases nx : x∈tsupport ψ
  · exact hz x nx
  · rw [image_eq_zero_of_notMem_tsupport nx,zero_mul,add_zero]
    exact c.map_source q

/-- Compact source sets sent into open target sets by the original map remain there for
all sufficiently small perturbation parameters. -/
theorem surfaceChartBumped_preserves_compact_in_open {c : OpenPartialHomeomorph Y ℂ} {u : C(X,Y)} {ψ : C(X,ℂ)}
    (supp : tsupport ψ⊆u ⁻¹' c.source) {K : Set X} (k : IsCompact K) {V : Set Y} (op : IsOpen V)
    (inside : MapsTo u K V) : ∀ᶠ z : ℂ in 𝓝 0,∀ x∈K,surfaceChartBumped c u ψ z x∈V := by
  apply k.eventually_forall_of_forall_eventually
  intro x hx
  exact (surfaceChartBumped_joint_continuousAt supp 0 x (fun q=>by simpa only [mul_zero,add_zero] using c.map_source q)).eventually
    (op.mem_nhds (by change surfaceChartBumped c u ψ 0 x ∈ V; rw [surfaceChartBumped_zero]; exact inside hx))

theorem surfaceChartBumped_small_homotopy {c : OpenPartialHomeomorph Y ℂ} {u : C(X,Y)} {ψ : C(X,ℂ)}
    (supp : tsupport ψ⊆u ⁻¹' c.source) (z : ℂ)
    (stays : ∀ r∈Icc (0:ℝ) 1,∀ x,u x∈c.source → c (u x)+ψ x*(r • z)∈c.target) :
    ∃ v : C(X,Y),(∀ x,v x=surfaceChartBumped c u ψ z x) ∧ ContinuousMap.Homotopic u v := by
  have cm : Continuous (fun p : unitInterval×X=>surfaceChartBumped c u ψ (p.1.1 • z) p.2) := by
    rw [continuous_iff_continuousAt]
    intro p
    have j : Continuous (fun p : unitInterval×X=>((p.1.1 • z),p.2)) :=
      ((continuous_subtype_val.comp continuous_fst).smul continuous_const).prodMk continuous_snd
    exact ContinuousAt.comp (g := fun q : ℂ × X => surfaceChartBumped c u ψ q.1 q.2) (f := fun p : unitInterval × X => (p.1.1 • z, p.2)) (surfaceChartBumped_joint_continuousAt supp _ p.2 (stays p.1 p.1.2 p.2)) j.continuousAt
  let v : C(X,Y) := ⟨surfaceChartBumped c u ψ z,by
    have h := cm.comp (continuous_const.prodMk (continuous_id (X:=X)) : Continuous (fun x : X=>((1:unitInterval),x)))
    have h1 : ((1 : unitInterval) : ℝ) = 1 := rfl; simpa only [Function.comp_def,h1,one_smul] using h⟩
  refine ⟨v,fun _=>rfl,⟨⟨⟨_,cm⟩,?_,?_⟩⟩⟩
  · intro x
    change surfaceChartBumped c u ψ ((0:ℝ) • z) x=u x
    rw [zero_smul,surfaceChartBumped_zero]
  · intro x
    change surfaceChartBumped c u ψ ((1:ℝ) • z) x=_
    rw [one_smul]
    rfl

end TwoAxisHelicoid.Paper
