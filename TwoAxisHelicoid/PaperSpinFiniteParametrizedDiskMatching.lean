import TwoAxisHelicoid.PaperSpinPairedDiskCompression
import TwoAxisHelicoid.PaperSpinFiniteDiskCenterGerms
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Metric
open scoped Topology ContDiff Manifold
local notation "Rp" => 𝓘(ℝ,ℂ)
variable {Y:Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y] [ConnectedSpace Y]
variable {ι:Type*} [Fintype ι]

/-- Match the parametrizations of all closed inner disks at once, including
an open collar beyond each prescribed radius. Support is compact in the
chosen region of motion. -/
theorem spin_finite_parametrized_disk_matching (U:Set Y) (op:IsOpen U) (conn:IsPreconnected U)
    (c d:ι→SpinParamDisk Y) (a:ι→ℝ) (ap:∀i,0<a i) (ac:∀i,a i<(c i).radius) (ad:∀i,a i<(d i).radius)
    (insideC:∀i,(c i).disk (c i).radius⊆U) (insideD:∀i,(d i).disk (d i).radius⊆U)
    (disC:∀i j,i≠j→Disjoint ((c i).disk (c i).radius) ((c j).disk (c j).radius))
    (disD:∀i j,i≠j→Disjoint ((d i).disk (d i).radius) ((d j).disk (d j).radius)):
    ∃ (H:Y ≃ₘ^∞⟮Rp,Rp⟯ Y) (K:Set Y) (b:ι→ℝ),IsCompact K ∧ K⊆U ∧
      (∀i,a i<b i ∧ b i<(c i).radius ∧ b i<(d i).radius) ∧
      (∀i z,‖z‖≤b i→H ((c i).chart.symm z)=(d i).chart.symm z) ∧ ∀x∉K,H x=x:=by
  classical
  obtain ⟨M,K,kc,ku,germ,offM⟩:=spin_finite_disk_center_germs U op conn c d insideC insideD disC disD
  let b:=fun i=>(a i+min (c i).radius (d i).radius)/2
  have margin (i):a i<b i ∧ b i<(c i).radius ∧ b i<(d i).radius:=by
    have h:=lt_min (ac i) (ad i)
    dsimp [b]
    exact ⟨by linarith,(show (a i+min (c i).radius (d i).radius)/2<min (c i).radius (d i).radius by linarith).trans_le (min_le_left _ _),
      (show (a i+min (c i).radius (d i).radius)/2<min (c i).radius (d i).radius by linarith).trans_le (min_le_right _ _)⟩
  choose e ep eb using fun i=>Metric.mem_nhds_iff.mp (germ i)
  choose C D s sp _ small cEq dEq fc fd using fun i=>spin_paired_disk_compression (c i) (d i)
    ((ap i).trans (margin i).1) (ep i) (margin i).2.1 (margin i).2.2
  let SC:=fun i=>(c i).disk (c i).radius
  let SD:=fun i=>(d i).disk (d i).radius
  obtain ⟨A,onC,offC⟩:=spin_disjoint_actions_glue Finset.univ SC (fun i _ j _=>disC i j) C (fun i _=>fc i)
  obtain ⟨B,onD,offD⟩:=spin_disjoint_actions_glue Finset.univ SD (fun i _ j _=>disD i j) D (fun i _=>fd i)
  let H:=(A.trans M).trans B.symm
  let L:=K∪(⋃ i,SC i)∪(⋃ i,SD i)
  have lc:IsCompact L:=(kc.union (isCompact_iUnion (fun i=>(c i).disk_compact le_rfl))).union (isCompact_iUnion (fun i=>(d i).disk_compact le_rfl))
  have lu:L⊆U:=union_subset (union_subset ku (iUnion_subset insideC)) (iUnion_subset insideD)
  refine ⟨H,L,b,lc,lu,margin,?_,?_⟩
  · intro i z hz
    have mc:(c i).chart.symm z∈SC i:=⟨z,by simpa only [mem_closedBall,dist_zero_right] using hz.trans (margin i).2.1.le,rfl⟩
    have md:(d i).chart.symm z∈SD i:=⟨z,by simpa only [mem_closedBall,dist_zero_right] using hz.trans (margin i).2.2.le,rfl⟩
    have cact: A ((c i).chart.symm z)=(c i).chart.symm (s i • z):=(onC i (Finset.mem_univ _) _ mc).trans (cEq i z hz)
    have dact: B ((d i).chart.symm z)=(d i).chart.symm (s i • z):=(onD i (Finset.mem_univ _) _ md).trans (dEq i z hz)
    have member:s i • z∈ball (0:ℂ) (e i):=by
      rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (sp i)]
      exact (mul_le_mul_of_nonneg_left hz (sp i).le).trans_lt (small i)
    have equal:M ((c i).chart.symm (s i • z))=(d i).chart.symm (s i • z):=eb i member
    change B.symm (M (A ((c i).chart.symm z)))=_
    rw [cact,equal,←dact,B.symm_apply_apply]
  · intro x out
    have a0:=offC x (fun i _ z=>out (Or.inl (Or.inr (mem_iUnion.mpr ⟨i,z⟩))))
    have b0:=offD x (fun i _ z=>out (Or.inr (mem_iUnion.mpr ⟨i,z⟩)))
    have m0:=offM x (fun z=>out (Or.inl (Or.inl z)))
    change B.symm (M (A x))=x
    rw [a0,m0]
    exact (congrArg (fun y=>B.symm y) b0.symm).trans (B.symm_apply_apply x)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_finite_parametrized_disk_matching
