import TwoAxisHelicoid.PaperSpinResolvedSaddleHeight
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric Bundle Manifold Complex
open scoped Topology ContDiff Manifold SmoothPlanarSpin
local notation "Rplane" => 𝓘(ℝ,ℂ)
variable {Y:Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

omit [T2Space Y] [IsManifold 𝓘(ℂ) ω Y] in
theorem spin_resolved_arm_diagonal_germ {a e r:ℝ} (ap:0<a) (large:2*a<r)
    (c:PartialDiffeomorph Rplane Rplane Y ℂ ∞) (i n:Bool) :
    spinSaddlePhysicalArm c a e i n =ᶠ[𝓝 r] c.symm ∘ fun x=>if n then -(spinSaddleDiagonal x) else spinSaddleDiagonal x := by
  filter_upwards [lt_mem_nhds large] with x hx
  have h:spinSaddleGraph a e x=x := (spin_saddle_graph_tail_jet ap hx).1
  apply congrArg c.symm
  cases i <;> cases n <;> simp [spinSaddleAxisJet,spinSaddlePositiveJet,spinSaddleNegativeJet,spinSaddleDiagonal,h,mul_add]

theorem spin_actual_saddle_component_lifts_cooriented {f:Y→ℝ} (sf:ContMDiff Rplane 𝓘(ℝ) ∞ f)
    {h s η a R:ℝ} (positive:0<η) (compact:IsCompact (f ⁻¹' Icc (h-η) (h+η)))
    (c:PartialDiffeomorph Rplane Rplane Y ℂ ∞) {p:Y} (pc:p∈c.source) (center:c p=0)
    (disk:c.target=ball 0 R) (ss:s*s=1) (ap:0<a) (small:7*a<R)
    (model:∀x∈c.source,f x=h+s*((c x).re^2-(c x).im^2))
    (regular:∀y,f y∈Icc (h-η) (h+η)→y≠p→spinSurfaceRegularAt f y) (i:Bool) :
    ∃δ:ℝ,0<δ ∧ ∀e∈Ioo 0 δ,∀{J:Type} [Finite J] (u:J→SpinEmbeddedCircle Y),
      spinEmbeddedFamilyApart u → (⋃j,range (u j).curve.map)=spinSaddleResolvedFiber f h c a e i →
      ∃(j:Bool→J) (g:Bool→ℝ→ℝ),
        (∀n,Continuous (g n) ∧ (∀t∈Icc (-(4*a)) (4*a),(u (j n)).curve.map (g n t:OrientationCircle)=spinSaddlePhysicalArm c a e i n t) ∧
          (StrictMonoOn (g n) (Icc (-(4*a)) (4*a)) ∨ StrictAntiOn (g n) (Icc (-(4*a)) (4*a))) ∧
          |g n (4*a)-g n (-(4*a))|<1 ∧ ∀t∈Ioo (-(4*a)) (4*a),ContDiffAt ℝ ∞ (g n) t ∧ deriv (g n) t≠0) ∧
        (j false=j true→0<deriv (g false) (3*a)*deriv (g true) (3*a)) := by
  classical
  obtain ⟨d,dp,good⟩:=spin_resolved_saddle_is_regular_level sf positive compact c pc center disk ss ap small model regular i
  refine ⟨min d (a^2),lt_min dp (sq_pos_of_pos ap),?_⟩
  intro e he J _ u apart cover
  obtain ⟨ed,ea⟩:=lt_min_iff.mp he.2
  choose j g cg hit orient short germs using spin_saddle_arms_lift_to_measured_components c disk ap he.1 ea.le small i u apart cover
  refine ⟨j,g,fun n=>⟨cg n,hit n,orient n,short n,germs n⟩,?_⟩
  intro idx
  obtain ⟨F,sF,exactset,reg,germ⟩:=good e ⟨he.1,ed⟩
  let b:=3*a
  have bp:0<b:=by dsimp [b];positivity
  have large:2*a<b:=by dsimp [b];linarith
  have br:b∈Ioo (-(4*a)) (4*a):=by dsimp [b];constructor <;> linarith
  have any (n:Bool):circleRealParameter (u (j n)).curve.map ∘ g n =ᶠ[𝓝 b] spinSaddlePhysicalArm c a e i n:=by
    filter_upwards [Ioo_mem_nhds br.1 br.2] with t ht
    exact hit n t ⟨ht.1.le,ht.2.le⟩
  have ray₁:circleRealParameter (u (j false)).curve.map ∘ g false =ᶠ[𝓝 b] c.symm ∘ spinSaddleDiagonal :=
    (any false).trans (spin_resolved_arm_diagonal_germ ap large c i false)
  have ray₂:circleRealParameter (u (j false)).curve.map ∘ g true =ᶠ[𝓝 b] c.symm ∘ fun x=> -(spinSaddleDiagonal x) := by
    rw [idx];exact (any true).trans (spin_resolved_arm_diagonal_germ ap large c i true)
  have level (q:OrientationCircle):F ((u (j false)).curve.map q)=h:= by
    apply (show (⋃j,range (u j).curve.map)⊆F ⁻¹' {h} from (cover.trans exactset).subset)
    exact mem_iUnion.mpr ⟨j false,q,rfl⟩
  have neg:spinSaddleDiagonal (-b)= -(spinSaddleDiagonal b):=by simp [spinSaddleDiagonal]
  have tp:spinSaddleDiagonal b∈c.target:=disk ▸ spin_saddle_diagonal_in_disk ap small (abs_of_pos bp).le
  have tm: -(spinSaddleDiagonal b)∈c.target:=by rw [←neg,disk];exact spin_saddle_diagonal_in_disk ap small (by rw [abs_neg,abs_of_pos bp])
  let _ : PreconnectedSpace c.target := isPreconnected_iff_preconnectedSpace.mp (disk ▸ (convex_ball (0:ℂ) R).isPreconnected)
  have minus:=germ (-b) (by rw [abs_neg,abs_of_pos bp])
  rw [neg] at minus
  exact spin_two_diagonal_arc_lifts_have_same_orientation c (u (j false)) bp
    (fun z=>by rw [z,zero_mul] at ss;exact zero_ne_one ss)
    F sF level (fun q=>reg _ (level q)) tp tm (germ b (abs_of_pos bp)) minus (germs false b br).1 (germs true b br).1 ray₁ ray₂
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_actual_saddle_component_lifts_cooriented
