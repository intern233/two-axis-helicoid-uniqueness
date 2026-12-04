import TwoAxisHelicoid.PaperSpinSaddleActiveFamily
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric Function CategoryTheory
open scoped Topology ContDiff Manifold BigOperators
local notation "Rplane" => 𝓘(ℝ,ℂ)
variable {Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

theorem spin_reassemble_actual_saddle (c:PartialDiffeomorph Rplane Rplane Y ℂ ∞) (f:Y→ℝ) {h a e R:ℝ} (ap:0<a) (ep:0<e) (ea:e≤a^2)
    (disk:c.target=ball 0 R) (small:7*a<R) (i cross:Bool) (T:Set Y)
    (P:∀n,SpinExteriorArc (spinSaddlePhysicalArm c a e i n) (spinSaddlePhysicalArm c a e i (if cross then !n else n)) a)
    (qq:Disjoint ((P false).path '' Icc 0 1) ((P true).path '' Icc 0 1))
    (untouched:Disjoint T ((P false).path '' Icc 0 1 ∪ (P true).path '' Icc 0 1))
    (out:spinSaddleResolvedFiber f h c a e i \ spinSaddleCutSquare c a=T∪((P false).path '' Icc 0 1∪(P true).path '' Icc 0 1)):
    let H:=spinSaddleInnerSegment c ap ep ea disk small i
    ∃(J:Type) (_:Fintype J) (u:J→SpinEmbeddedCircle Y),spinEmbeddedFamilyApart u ∧
      Disjoint T (⋃j,range (u j).curve.map) ∧ spinSaddleResolvedFiber f h c a e i=T∪(⋃j,range (u j).curve.map) ∧
      (geometricSingularComplex (SurfaceNonzeroTangent Y)).homologyι 1 (∑j,(u j).curve.tangentClass)=
        ((H false).tangentEdge+(P false).segment.tangentEdge)+((H true).tangentEdge+(P true).segment.tangentEdge) ∧
      (Fintype.card J:ZMod 2)=if cross then 1 else 0 :=by
  intro H
  let Q (n:Bool):=(P n).segment
  let A:=spinSaddlePhysicalArm c a e i
  let F:=spinSaddleResolvedFiber f h c a e i
  let S:=spinSaddleCutSquare c a
  have inGeom:=spin_saddle_inner_segment_geometry c ap ep ea disk small i
  have ms:=fun n=>spin_inner_matches_exterior c ap ep ea disk small i n (if cross then !n else n) (P n)
  have inside:F∩S=(H false).interiorTrace∪(H true).interiorTrace:=by
    rw [(inGeom false).2.1,(inGeom true).2.1,spin_saddle_square_is_exactly_two_open_arcs ap ep ea c disk small]
    ext y;constructor
    · intro h;obtain ⟨n,hn⟩:=mem_iUnion.mp h;cases n;exact Or.inl hn;exact Or.inr hn
    · rintro (l|r);exact mem_iUnion.mpr ⟨false,l⟩;exact mem_iUnion.mpr ⟨true,r⟩
  have wide:Icc (-(3*a)) (3*a)⊆Icc (-(4*a)) (4*a):=by rintro t ⟨ht,ht'⟩;constructor <;> linarith
  have hf (n:Bool):(H n).support⊆F:=by
    rw [(inGeom n).1]
    rintro _ ⟨t,ht,rfl⟩
    exact (spin_saddle_physical_arm_geometry (f:=f) (h:=h) c disk ap ep ea small i n).2.2.1 t (wide ht)
  have hh:Disjoint (H false).support (H true).support:=by
    rw [(inGeom false).1,(inGeom true).1]
    exact (spin_saddle_physical_arms_disjoint ap ep ea c disk small i).mono (image_mono wide) (image_mono wide)
  exact spin_active_family_of_exact_saddle_partition H Q cross F S T (fun n=>(ms n).1) (fun n=>(ms n).2) inside out untouched hf
    (fun n=>(inGeom n).2.2) (fun n=>(P n).injective) hh qq
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_reassemble_actual_saddle
