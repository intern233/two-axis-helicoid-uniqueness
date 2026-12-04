import TwoAxisHelicoid.PaperSpinOrientedCircleParameters
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric Function
open scoped Topology ContDiff Manifold
local notation "Rplane" => 𝓘(ℝ,ℂ)
variable {Y:Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

theorem spin_actual_oriented_saddle_arms {f:Y→ℝ} (sf:ContMDiff Rplane 𝓘(ℝ) ∞ f)
    {h s η a R:ℝ} (positive:0<η) (compact:IsCompact (f ⁻¹' Icc (h-η) (h+η)))
    (c:PartialDiffeomorph Rplane Rplane Y ℂ ∞) {p:Y} (pc:p∈c.source) (center:c p=0)
    (disk:c.target=ball 0 R) (ss:s*s=1) (ap:0<a) (small:7*a<R)
    (model:∀x∈c.source,f x=h+s*((c x).re^2-(c x).im^2))
    (regular:∀y,f y∈Icc (h-η) (h+η)→y≠p→spinSurfaceRegularAt f y) (i:Bool) :
    ∃δ:ℝ,0<δ ∧ ∀e∈Ioo 0 δ,∀{J:Type} [Finite J] (u:J→SpinEmbeddedCircle Y),
      spinEmbeddedFamilyApart u → (⋃j,range (u j).curve.map)=spinSaddleResolvedFiber f h c a e i →
      ∃(v:J→SpinEmbeddedCircle Y) (j:Bool→J) (g:Bool→ℝ→ℝ), (∀k,range (v k).curve.map=range (u k).curve.map) ∧
        ∀n,Continuous (g n) ∧ (∀t∈Icc (-(4*a)) (4*a),(v (j n)).curve.map (g n t:OrientationCircle)=spinSaddlePhysicalArm c a e i n t) ∧
          StrictMonoOn (g n) (Icc (-(4*a)) (4*a)) ∧ g n (4*a)<g n (-(4*a))+1 ∧
          ∀t∈Ioo (-(4*a)) (4*a),ContDiffAt ℝ ∞ (g n) t ∧ 0<deriv (g n) t := by
  classical
  obtain ⟨δ,dp,all⟩:=spin_actual_saddle_component_lifts_cooriented sf positive compact c pc center disk ss ap small model regular i
  refine ⟨δ,dp,?_⟩
  intro e he J _ u apart cover
  obtain ⟨j,g,geom,coor⟩:=all e he u apart cover
  let b:=3*a
  let rev (k:J):=decide (if k=j false then deriv (g false) b<0 else k=j true ∧ deriv (g true) b<0)
  have choice (n:Bool):rev (j n)=true ↔ deriv (g n) b<0 :=by
    cases n
    · simp [rev]
    · by_cases eq:j true=j false
      · simp only [rev,eq,ite_true,decide_eq_true_eq]
        have d:=coor eq.symm
        change 0<deriv (g false) b*deriv (g true) b at d
        rcases mul_pos_iff.mp d with hh|hh
        · exact ⟨fun x=>False.elim ((not_lt_of_ge hh.1.le) x),fun x=>False.elim ((not_lt_of_ge hh.2.le) x)⟩
        · exact ⟨fun _=>hh.2,fun _=>hh.1⟩
      · simp [rev,eq]
  refine ⟨fun k=>spinChooseCircleOrientation (rev k) (u k),j,fun n=>spinOrientParameter (rev (j n)) (g n),
    fun k=>spin_choice_preserves_range _ _,?_⟩
  intro n
  obtain ⟨cg,hit,mon,short,sm⟩:=geom n
  have br:b∈Ioo (-(4*a)) (4*a):=by dsimp [b];constructor <;> linarith
  obtain ⟨m,d⟩:=spin_parameter_sign_normalization br mon sm _ (choice n)
  refine ⟨?_,fun t ht=>(spin_choice_preserves_parameter _ _ _ _).trans (hit t ht),m,?_,d⟩
  · change Continuous (spinOrientParameter (rev (j n)) (g n))
    cases rev (j n)
    · exact cg
    · exact cg.neg
  · obtain ⟨lo,up⟩:=abs_lt.mp short
    change spinOrientParameter (rev (j n)) (g n) (4*a)<spinOrientParameter (rev (j n)) (g n) (-(4*a))+1
    cases rev (j n)
    · change g n (4*a)<g n (-(4*a))+1;linarith
    · change -(g n (4*a))< -(g n (-(4*a)))+1;linarith
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_actual_oriented_saddle_arms
