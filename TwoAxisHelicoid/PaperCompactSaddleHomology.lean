import TwoAxisHelicoid.PaperGeneralSpinHomologyClauses

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology TopologicalSpace Metric Function Bundle CategoryTheory CollarDeformation
open Manifold SmoothPlanarSpin Complex
open scoped Topology ContDiff Manifold BigOperators SmoothPlanarSpin
local notation "Rplane" => 𝓘(ℝ,ℂ)
local notation "PI" => ModelWithCorners.prod Rplane 𝓘(ℝ)
section
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y] 

theorem h1_tangent_class_projects (u:SpinEmbeddedCircle Y) :
    geometricSingularH1Map nonzeroTangentProjection u.curve.tangentClass=u.homology :=by
  rw [←spin_embedded_circle_tangent_class,geometricCircleHomologyClass_map]
  apply congrArg geometricCircleHomologyClass
  ext1 q
  obtain ⟨t,rfl⟩:=QuotientAddGroup.mk_surjective q
  rfl

theorem h1_chart_tangent_loop_projects_zero (c:PartialDiffeomorph Rplane Rplane Y ℂ ∞)
    {R:ℝ} (rp:0<R) (disk:c.target=ball 0 R) {z:c.target × PuncturedComplexSpinFiber} (l:Path z z):
    geometricSingularH1Map nonzeroTangentProjection (geometricLoopHomologyClass (l.map (spinCoordinateTangentInsertion c).continuous))=0 :=by
  let : ContractibleSpace c.target:=by rw [disk];exact (convex_ball ..).contractibleSpace ⟨0,mem_ball_self rp⟩
  let : Subsingleton (geometricSingularH1 c.target):=geometricSingularH1_subsingleton_of_simplyConnected
  let p : C(c.target × PuncturedComplexSpinFiber,c.target):=ContinuousMap.fst
  let inc:C(c.target,Y):=⟨fun v=>c.symm v.val,c.toOpenPartialHomeomorph.continuousOn_symm.domRestrict⟩
  have zc:geometricLoopHomologyClass (l.map p.continuous)=0:=Subsingleton.elim .. 
  rw [geometricLoopHomologyClass_map]
  change geometricLoopHomologyClass ((l.map p.continuous).map inc.continuous)=0
  rw [←geometricLoopHomologyClass_map,zc,map_zero]
omit [IsManifold 𝓘(ℂ, ℂ) ω Y] in
theorem h1_saddle_four_jets_in_disk (c:PartialDiffeomorph Rplane Rplane Y ℂ ∞)
    {a e R:ℝ} (ap:0<a) (ep:0<e) (ea:e≤a^2) (small:7*a<R) (disk:c.target=ball 0 R) :
    let x (t:unitInterval):=3*a*(2*t.val-1)
    let raw (w:c.target × PuncturedComplexSpinFiber):ℂ × ℂ := (w.1.val,w.2.val)
    ∃ (A B C D:c.target × PuncturedComplexSpinFiber) (p:Path A B) (q:Path B C) (u:Path C D) (v:Path D A),
      (∀t,raw (p t)=spinSaddlePositiveJet a e (x t)) ∧ (∀t,raw (q t)=spinSaddleNegativeJet a e (-(x t))) ∧
      (∀t,raw (u t)= -spinSaddlePositiveJet a e (x t)) ∧ (∀t,raw (v t)= -spinSaddleNegativeJet a e (-(x t)))  := by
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
  exact ⟨P 0,P 1,U 0,U 1,p,q,u,v,fun _=>rfl,fun _=>rfl,fun _=>rfl,fun _=>rfl⟩
theorem h1_actual_saddle_tangent_defect_projects_zero (c:PartialDiffeomorph Rplane Rplane Y ℂ ∞) {a e R:ℝ}
    (ap:0<a) (ep:0<e) (ea:e≤a^2) (disk:c.target=ball 0 R) (small:7*a<R):
    let H:=spinSaddleInnerSegment c ap ep ea disk small
    ∃d:geometricSingularH1 (SurfaceNonzeroTangent Y),geometricSingularH1Map nonzeroTangentProjection d=0 ∧
      (geometricSingularComplex (SurfaceNonzeroTangent Y)).homologyι 1 d=
        ((H true false).tangentEdge+(H true true).tangentEdge)-((H false false).tangentEdge+(H false true).tangentEdge) :=by
  intro H
  obtain ⟨_,_,_,_,p,q,u,v,pp,qq,uu,vv⟩:=h1_saddle_four_jets_in_disk c ap ep ea small disk
  let F:=spinCoordinateTangentInsertion c
  have wp:=spin_saddle_inner_edge_from_chart c ap ep ea disk small true false p pp
  have wu:=spin_saddle_inner_edge_from_chart c ap ep ea disk small true true u uu
  have wq: (H false false).tangentEdge=generalPathEdgeClass (q.symm.map F.continuous) :=by
    apply spin_saddle_inner_edge_from_chart
    intro t
    have eq:=qq (unitInterval.symm t)
    change _=spinSaddleNegativeJet a e (-(3*a*(2*(1-t.val)-1))) at eq
    rw [show -(3*a*(2*(1-t.val)-1))=3*a*(2*t.val-1) by ring] at eq
    exact eq
  have wv:(H false true).tangentEdge=generalPathEdgeClass (v.symm.map F.continuous) :=by
    apply spin_saddle_inner_edge_from_chart
    intro t
    have eq:=vv (unitInterval.symm t)
    change _= -spinSaddleNegativeJet a e (-(3*a*(2*(1-t.val)-1))) at eq
    rw [show -(3*a*(2*(1-t.val)-1))=3*a*(2*t.val-1) by ring] at eq
    exact eq
  change (H false false).tangentEdge=generalPathEdgeClass (q.map F.continuous).symm at wq
  change (H false true).tangentEdge=generalPathEdgeClass (v.map F.continuous).symm at wv
  rw [generalPathEdgeClass_symm] at wq wv
  refine ⟨_,h1_chart_tangent_loop_projects_zero c ((by positivity:0<7*a).trans small) disk ((p.trans q).trans (u.trans v)),?_⟩
  dsimp only [H] at wq wv ⊢
  rw [wp,wu,wq,wv,generalLoopClass_opcycles]
  simp only [Path.map_trans,generalPathEdgeClass_trans,F]
  abel
theorem h1_saddle_difference_cancels {J K:Type} [Fintype J] [Fintype K] (u:J→SpinEmbeddedCircle Y) (v:K→SpinEmbeddedCircle Y)
    (d:geometricSingularH1 (SurfaceNonzeroTangent Y)) (zero:geometricSingularH1Map nonzeroTangentProjection d=0)
    (sign:let X:=∑j,(u j).curve.tangentClass
          let W:=∑k,(v k).curve.tangentClass
          let ι:=(geometricSingularComplex (SurfaceNonzeroTangent Y)).homologyι 1
          ι X-ι W=ι d ∨ ι W-ι X=ι d):
    spinEmbeddedTotalH1 u=spinEmbeddedTotalH1 v :=by
  let ι:=(geometricSingularComplex (SurfaceNonzeroTangent Y)).homologyι 1
  have inject:Injective ι:=(ModuleCat.mono_iff_injective ι).mp inferInstance
  have cancels {x y:geometricSingularH1 (SurfaceNonzeroTangent Y)} (h:ι x-ι y=ι d):
      geometricSingularH1Map nonzeroTangentProjection x=geometricSingularH1Map nonzeroTangentProjection y:=by
    have eq:x-y=d:=by apply inject;rw [map_sub];exact h
    apply sub_eq_zero.mp
    rw [←map_sub,eq,zero]
  exact (sign.elim (fun e=>by simpa only [map_sum,h1_tangent_class_projects,spinEmbeddedTotalH1] using cancels e)
    (fun e=>by simpa only [map_sum,h1_tangent_class_projects,spinEmbeddedTotalH1] using (cancels e).symm))

end
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.h1_tangent_class_projects
#print axioms TwoAxisHelicoid.Paper.h1_chart_tangent_loop_projects_zero
#print axioms TwoAxisHelicoid.Paper.h1_saddle_four_jets_in_disk
#print axioms TwoAxisHelicoid.Paper.h1_actual_saddle_tangent_defect_projects_zero
#print axioms TwoAxisHelicoid.Paper.h1_saddle_difference_cancels
