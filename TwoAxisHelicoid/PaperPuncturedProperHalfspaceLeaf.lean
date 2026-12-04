import TwoAxisHelicoid.PaperPuncturedHalfspaceHeightMinimum
import TwoAxisHelicoid.PaperSingleLeafPuncturedProperness
import TwoAxisHelicoid.PaperHalfspacePhysicalCoordinates
import TwoAxisHelicoid.PaperAffineLeafHeightMinimum

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Topology Metric InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- A real blowdown leaf in a closed halfspace through the puncture,
intrinsically proper in the punctured three-space, lies at one constant
height. Neither removability of the puncture nor completeness in the
unweighted physical metric is needed. -/
theorem BlowdownRegularAtlas.punctured_proper_halfspace_leaf_has_constant_height
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} {S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L) {x:E3} (reg:x∈L \ S)
    (n:E3) (unit:‖n‖=1) (away:0∉A.leaf x) (half:∀ v∈A.leaf x,0≤⟪v,n⟫)
    (shell:letI:=A.intrinsicLeafTopology reg
      ∀ a>0,∀ b:ℝ,IsCompact {q:IntrinsicBlowdownLeaf A x|a≤‖q.position‖ ∧ ‖q.position‖≤b}):
    ∃ d:ℝ,∀ v∈A.leaf x,⟪v,n⟫=d:=by
  let _:=A.intrinsicLeafTopology reg
  let _:=A.intrinsicLeafChartedSpace reg
  let _:=A.intrinsicLeaf_hausdorff reg
  obtain ⟨O,turn⟩:=exists_isometry_with_prescribed_third_coordinate n unit
  let X:=IntrinsicBlowdownLeaf.position (A:=A) (x:=x)
  let Y:=O ∘ X
  let p:IntrinsicBlowdownLeaf A x:=⟨x,A.mem_leaf_self x⟩
  have cY:Continuous Y:=O.continuous.comp (A.intrinsicLeaf_position_continuous reg)
  have nz(q:IntrinsicBlowdownLeaf A x):X q≠0:=fun eq=>away (eq ▸ q.mem_leaf)
  have rY(q:IntrinsicBlowdownLeaf A x):‖Y q‖=‖q.position‖:=O.norm_map _
  obtain ⟨q,low⟩:=punctured_proper_minimal_halfspace_height_attains_min cY p
    (fun q h=>nz q (O.injective (h.trans O.map_zero.symm)))
    (fun q=>(turn (X q)).symm ▸ half q.position q.mem_leaf)
    (fun a ap b=>by simpa only [rY] using shell a ap b)
    (by
      intro v
      let e:=chartAt ℂ v
      have vs:v∈e.source:=mem_chart_source ℂ v
      have vt:e v∈e.target:=e.map_source vs
      refine ⟨e.symm,e v,e.left_inv vs,e.symm.continuousAt vt,?_⟩
      have data:=physical_geometry_of_harmonic_immersion_chart e (A.intrinsicLeaf_chart_geometry reg e (chart_mem_atlas ℂ v)).2 vt
      have eq:coordinateToEuclidean ∘ (IntrinsicBlowdownLeaf.cartesian A (x:=x) ∘ e.symm)=X ∘ e.symm:=by
        funext w
        exact surfaceEuclidean_toCartesian _
      rw [eq] at data
      exact rotated_physical_harmonic_conformal_immersion O data.1 data.2.1 data.2.2)
  let T:=innerSL ℝ n
  have eqT(v:E3):T v=⟪v,n⟫:=by change ⟪n,v⟫=⟪v,n⟫;exact real_inner_comm _ _
  have best(v:IntrinsicBlowdownLeaf A x):⟪q.position,n⟫≤⟪v.position,n⟫:=by
    rw [←turn q.position,←turn v.position]
    exact low v
  have nn(v:IntrinsicBlowdownLeaf A x):0≤T (v.position-q.position):=by
    rw [map_sub,eqT,eqT]
    exact sub_nonneg.mpr (best v)
  rcases A.intrinsicLeaf_affine_height_strong_minimum reg T q.position nn with pos|all
  · have contra:=pos q
    simp only [sub_self,map_zero,lt_self_iff_false] at contra
  · refine ⟨⟪q.position,n⟫,fun v hv=>?_⟩
    have equal:=all ⟨v,hv⟩
    change T (v-q.position)=0 at equal
    rwa [map_sub,eqT,eqT,sub_eq_zero] at equal

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.punctured_proper_halfspace_leaf_has_constant_height
