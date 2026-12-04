import TwoAxisHelicoid.PaperSpinCutMulticurveExterior
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric Function
open scoped Topology ContDiff Manifold
local notation "Rplane" => 𝓘(ℝ,ℂ)
variable {Y:Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

theorem spin_actual_saddle_has_common_exterior_arcs {f:Y→ℝ} (sf:ContMDiff Rplane 𝓘(ℝ) ∞ f)
    {h s η a R:ℝ} (positive:0<η) (compact:IsCompact (f ⁻¹' Icc (h-η) (h+η)))
    (c:PartialDiffeomorph Rplane Rplane Y ℂ ∞) {p:Y} (pc:p∈c.source) (center:c p=0)
    (disk:c.target=ball 0 R) (ss:s*s=1) (ap:0<a) (small:7*a<R)
    (model:∀x∈c.source,f x=h+s*((c x).re^2-(c x).im^2))
    (regular:∀y,f y∈Icc (h-η) (h+η)→y≠p→spinSurfaceRegularAt f y) (i:Bool) :
    ∃δ:ℝ,0<δ ∧ ∀e∈Ioo 0 δ,∀{J:Type} [Finite J] (u:J→SpinEmbeddedCircle Y),
      spinEmbeddedFamilyApart u → (⋃k,range (u k).curve.map)=spinSaddleResolvedFiber f h c a e i →
      let A:=spinSaddlePhysicalArm c a e i
      ∃(j:Bool→J) (cross:Bool) (P:∀n,SpinExteriorArc (A n) (A (if cross then !n else n)) a),
        (cross=true ↔ j false=j true) ∧
        Disjoint ((P false).path '' Icc 0 1) ((P true).path '' Icc 0 1) ∧
        Disjoint (spinUntouchedSupport u j) ((P false).path '' Icc 0 1 ∪ (P true).path '' Icc 0 1) ∧
        ∀k:Bool,spinSaddleResolvedFiber f h c a e k \ spinSaddleCutSquare c a=
          spinUntouchedSupport u j ∪ ((P false).path '' Icc 0 1 ∪ (P true).path '' Icc 0 1) := by
  classical
  obtain ⟨d,dp,build⟩:=spin_actual_oriented_saddle_arms sf positive compact c pc center disk ss ap small model regular i
  refine ⟨min d (a^2),lt_min dp (sq_pos_of_pos ap),?_⟩
  intro e he J _ u apart cover A
  obtain ⟨ed,ea⟩:=lt_min_iff.mp he.2
  obtain ⟨v,j,g,same,lifts⟩:=build e ⟨he.1,ed⟩ u apart cover
  have va:spinEmbeddedFamilyApart v:=by intro x y ne;rw [same x,same y];exact apart ne
  let b:=3*a
  have ab: -(3*a)≤3*a:=by linarith
  have wide:Icc (-(3*a)) (3*a)⊆Icc (-(4*a)) (4*a):=by rintro t ⟨ht,ht'⟩;constructor <;> linarith
  have dis:=spin_saddle_physical_arms_disjoint ap he.1 ea.le c disk small i
  let data (n:Bool):SpinMeasuredArmOn (v (j n)) (A n) a:=⟨g n,(lifts n).1,(lifts n).2.1,(lifts n).2.2.1,(lifts n).2.2.2.1,(lifts n).2.2.2.2⟩
  obtain ⟨cross,P,matching,pq,_,cut⟩:=spin_cut_measured_arm_pair v j A ap va data (dis.mono (image_mono wide) (image_mono wide))
  let V (n:Bool):=range (u (j n)).curve.map
  let F:=spinSaddleResolvedFiber f h c a e i
  let S:=spinSaddleCutSquare c a
  let X (n:Bool):=A n '' Ioo (-b) b
  have both:F∩S=X false∪X true:=by
    rw [spin_saddle_square_is_exactly_two_open_arcs ap he.1 ea.le c disk small]
    ext y;constructor
    · intro hy;obtain ⟨n,hn⟩:=mem_iUnion.mp hy;cases n;exact Or.inl hn;exact Or.inr hn
    · rintro (l|r);exact mem_iUnion.mpr ⟨false,l⟩;exact mem_iUnion.mpr ⟨true,r⟩
  have in₀ (n:Bool):X n⊆V n:=by
    rintro y ⟨t,ht,rfl⟩
    apply (same (j n)).subset
    exact ⟨(g n t:OrientationCircle),(data n).hits t (wide (Ioo_subset_Icc_self ht))⟩
  have inBoth:F∩S⊆V false∪V true:=both ▸ union_subset_union (in₀ false) (in₀ true)
  rw [same (j false),same (j true)] at cut
  have eqcut:(V false∪V true) \ (F∩S)=(P false).path '' Icc 0 1 ∪ (P true).path '' Icc 0 1:=both ▸ cut
  obtain ⟨exts,untouched⟩:=spin_remove_two_arm_components u j apart F S _ _ cover inBoth eqcut
  refine ⟨j,cross,P,matching,pq,untouched,?_⟩
  have flip:=spin_saddle_fibers_agree_off_square ap he.1 ea.le c f h
  intro k
  have equ:spinSaddleResolvedFiber f h c a e k \ S=F \ S:=by
    cases k <;> cases i
    · rfl
    · exact flip.symm
    · exact flip
    · rfl
  exact equ.trans exts
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_actual_saddle_has_common_exterior_arcs
