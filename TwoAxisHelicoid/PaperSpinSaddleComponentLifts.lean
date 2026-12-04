import TwoAxisHelicoid.PaperSpinResolvedSaddleArcs
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric
open scoped Topology ContDiff Manifold
local notation "Rplane" => 𝓘(ℝ,ℂ)
variable {Y:Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

omit [IsManifold 𝓘(ℂ) ω Y] in
theorem spin_connected_subset_of_finite_circle_cover {J:Type} [Finite J] (v:J→SpinEmbeddedCircle Y)
    (apart:spinEmbeddedFamilyApart v) {S:Set Y} (con:IsConnected S) (cover:S⊆⋃j,range (v j).curve.map) :
    ∃j,S⊆range (v j).curve.map := by
  obtain ⟨x,xs⟩:=con.nonempty
  obtain ⟨j,hit⟩:=mem_iUnion.mp (cover xs)
  let L:=⋃ k:{i:J // i≠j},range (v k.val).curve.map
  have dis:Disjoint (range (v j).curve.map) L := by
    apply disjoint_left.mpr
    intro p pj plo
    obtain ⟨k,pk⟩:=mem_iUnion.mp plo
    exact disjoint_left.mp (apart k.property.symm) pj pk
  have all:S⊆range (v j).curve.map ∪ L := by
    intro p pu
    obtain ⟨k,pk⟩:=mem_iUnion.mp (cover pu)
    by_cases eq:k=j
    · exact Or.inl (eq ▸ pk)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨k,eq⟩,pk⟩)
  have closed (i:J):IsClosed (range (v i).curve.map) := (isCompact_range (v i).curve.map.continuous).isClosed
  have cl:IsClosed L:=isClosed_iUnion_of_finite (fun k:{i:J // i≠j}=>closed k.val)
  refine ⟨j,?_⟩
  intro p ps
  by_contra bad
  obtain ⟨_,_,a,b⟩:=isPreconnected_closed_iff.mp con.isPreconnected _ _ (closed j) cl all ⟨x,xs,hit⟩ ⟨p,ps,(all ps).resolve_left bad⟩
  exact disjoint_left.mp dis a b

theorem spin_saddle_arms_lift_to_measured_components {f:Y→ℝ} {a e h R:ℝ} (c:PartialDiffeomorph Rplane Rplane Y ℂ ∞)
    (disk:c.target=ball 0 R) (ap:0<a) (ep:0<e) (ea:e≤a^2) (small:7*a<R)
    (i:Bool) {J:Type} [Finite J] (u:J→SpinEmbeddedCircle Y) (apart:spinEmbeddedFamilyApart u)
    (cover:(⋃j,range (u j).curve.map)=spinSaddleResolvedFiber f h c a e i) (n:Bool) :
    let A:=spinSaddlePhysicalArm c a e i n
    ∃(j:J) (g:ℝ→ℝ),Continuous g ∧ (∀t∈Icc (-(4*a)) (4*a),(u j).curve.map (g t:OrientationCircle)=A t) ∧
      (StrictMonoOn g (Icc (-(4*a)) (4*a)) ∨ StrictAntiOn g (Icc (-(4*a)) (4*a))) ∧
      |g (4*a)-g (-(4*a))|<1 ∧ ∀t∈Ioo (-(4*a)) (4*a),ContDiffAt ℝ ∞ g t ∧ deriv g t≠0 := by
  intro A
  have ab: -(4*a)<4*a := by linarith
  obtain ⟨cg,inj,subset,germs⟩:=spin_saddle_physical_arm_geometry (f:=f) (h:=h) c disk ap ep ea small i n
  have con: IsConnected (A '' Icc (-(4*a)) (4*a)) := (isConnected_Icc ab.le).image A cg
  obtain ⟨j,inJ⟩:=spin_connected_subset_of_finite_circle_cover u apart con (by rintro _ ⟨t,ht,rfl⟩;exact cover.symm ▸ subset t ht)
  obtain ⟨g,gc,eq,mon,short⟩:=spin_real_lift_of_embedded_arc (u j) ab cg inj inJ
  refine ⟨j,g,gc,eq,mon,short,?_⟩
  intro t ht
  apply spin_smooth_lift_of_regular_arc (u j) gc.continuousAt (germs t ⟨ht.1.le,ht.2.le⟩)
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
  exact eq x ⟨hx.1.le,hx.2.le⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_saddle_arms_lift_to_measured_components
