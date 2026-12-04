import TwoAxisHelicoid.PaperSpinDiskAntipodalTangent
import TwoAxisHelicoid.PaperSpinSaddleGraphJets
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Bundle Manifold Metric SmoothPlanarSpin CategoryTheory
open scoped Topology ContDiff Manifold SmoothPlanarSpin
local notation "Rplane" => 𝓘(ℝ,ℂ)
variable {Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
variable (E : Y→Type*) [∀b,TopologicalSpace (E b)] [∀b,AddCommGroup (E b)] [∀b,Module ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [ContMDiffVectorBundle ∞ ℂ E Rplane]
    (μ:Bundle.TotalSpace ℂ E→SurfaceCotangentTotal (Y:=Y)) (sq:IsSurfaceSpinSquare E μ)

/-- The four genuine tangent paths from the two explicit local resolutions
form a closed loop in the surface's punctured tangent bundle. Its spin
double-cover monodromy is one, including for orientation-reversing real
Morse coordinates. -/
theorem spin_saddle_four_jets_have_odd_cycle (c:PartialDiffeomorph Rplane Rplane Y ℂ ∞)
    {a e R:ℝ} (ap:0<a) (ep:0<e) (ea:e≤a^2) (small:7*a<R) (disk:c.target=ball 0 R) :
    let x (t:unitInterval):=3*a*(2*t.val-1)
    let raw (w:c.target × PuncturedComplexSpinFiber):ℂ × ℂ := (w.1.val,w.2.val)
    ∃ (A B C D:c.target × PuncturedComplexSpinFiber) (p:Path A B) (q:Path B C) (u:Path C D) (v:Path D A),
      (∀t,raw (p t)=spinSaddlePositiveJet a e (x t)) ∧ (∀t,raw (q t)=spinSaddleNegativeJet a e (-(x t))) ∧
      (∀t,raw (u t)= -spinSaddlePositiveJet a e (x t)) ∧ (∀t,raw (v t)= -spinSaddleNegativeJet a e (-(x t))) ∧
      surfaceTangentSpinCharacter E μ sq (geometricLoopHomologyClass
        (((p.trans q).trans (u.trans v)).map (spinCoordinateTangentInsertion c).continuous))=1 := by
  intro x raw
  have cx:Continuous x := by change Continuous (fun t:unitInterval=>3*a*(2*t.val-1));fun_prop
  have bound (t:unitInterval):|x t|≤3*a := by
    apply abs_le.mpr
    dsimp [x]
    constructor <;> nlinarith [mul_nonneg ap.le t.2.1,mul_nonneg ap.le (sub_nonneg.mpr t.2.2)]
  obtain ⟨sp,sn⟩:=spin_saddle_chart_jets_continuous ap ep
  let L (t:unitInterval):=spinSaddlePositiveJet a e (x t)
  let J (t:unitInterval):=spinSaddleNegativeJet a e (-(x t))
  have lg (t:unitInterval):‖(L t).1‖<7*a ∧ (L t).2≠0 := by
    have m:=spin_saddle_jets_in_disk ap ep ea (bound t);exact ⟨m.1,m.2.2.1⟩
  have jg (t:unitInterval):‖(J t).1‖<7*a ∧ (J t).2≠0 := by
    have m:=spin_saddle_jets_in_disk ap ep ea (t:= -(x t)) (by simpa only [abs_neg] using bound t)
    exact ⟨m.2.1,m.2.2.2⟩
  have l0:x 0= -(3*a) := by dsimp [x];ring
  have l1:x 1=3*a := by dsimp [x];ring
  have h:=spin_saddle_graph_tail_jet (e:=e) ap (show 2*a<3*a by linarith)
  have mid:L 1=J 0 := by
    simp [L,J,l0,l1,spinSaddlePositiveJet,spinSaddleNegativeJet,h.1,h.2.1]
  have opp:J 1= -L 0 := by
    simp [L,J,l0,l1,spinSaddlePositiveJet,spinSaddleNegativeJet,h.2.2.1,h.2.2.2]
    ring_nf;trivial
  let lift (F:C(unitInterval,ℂ × ℂ)) (m:∀t,‖(F t).1‖<7*a ∧ (F t).2≠0):C(unitInterval,c.target × PuncturedComplexSpinFiber) :=
    ⟨fun t=>(⟨(F t).1,disk ▸ (show (F t).1∈ball 0 R by rw [mem_ball,dist_zero_right];exact (m t).1.trans small)⟩,⟨(F t).2,(m t).2⟩),
      ((continuous_fst.comp F.continuous).subtype_mk _).prodMk ((continuous_snd.comp F.continuous).subtype_mk _)⟩
  let CL:C(unitInterval,ℂ × ℂ):=⟨L,sp.comp cx⟩
  let CJ:C(unitInterval,ℂ × ℂ):=⟨J,sn.comp cx.neg⟩
  let P:=lift CL lg
  let Q:=lift CJ jg
  let U:=lift (-CL) (fun t=>⟨by change ‖-(L t).1‖<7*a;rw [norm_neg];exact (lg t).1,neg_ne_zero.mpr (lg t).2⟩)
  let V:=lift (-CJ) (fun t=>⟨by change ‖-(J t).1‖<7*a;rw [norm_neg];exact (jg t).1,neg_ne_zero.mpr (jg t).2⟩)
  have equal {i j:c.target × PuncturedComplexSpinFiber} (eq:raw i=raw j):i=j :=
    Prod.ext (Subtype.ext (congrArg Prod.fst eq)) (Subtype.ext (congrArg Prod.snd eq))
  let p:Path (P 0) (P 1):=⟨P,rfl,rfl⟩
  let q:Path (P 1) (U 0):=⟨Q,equal mid.symm,equal opp⟩
  let u:Path (U 0) (U 1):=⟨U,rfl,rfl⟩
  let v:Path (U 1) (P 0):=⟨V,equal (congrArg Neg.neg mid.symm),equal (by change -J 1=L 0;rw [opp,neg_neg])⟩
  refine ⟨P 0,P 1,U 0,U 1,p,q,u,v,fun _=>rfl,fun _=>rfl,fun _=>rfl,fun _=>rfl,?_⟩
  apply spin_disk_antipodal_tangent_loop E μ sq c ((by positivity:0<7*a).trans small) disk
  intro t
  simp only [Path.trans_apply]
  split_ifs <;> rfl
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_saddle_four_jets_have_odd_cycle
