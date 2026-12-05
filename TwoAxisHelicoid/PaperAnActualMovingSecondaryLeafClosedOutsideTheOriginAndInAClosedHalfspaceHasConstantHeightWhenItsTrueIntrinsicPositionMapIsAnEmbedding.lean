import TwoAxisHelicoid.PaperOnEveryGenuineTranslatedSecondaryLeafTheActualRadiallyCompletePositiveHalfspaceGeometryProvidesARealPlaneCoverWithAHarmonicConformalEntirePlaneOrDiskParameter
import TwoAxisHelicoid.PaperPuncturedProperHalfspaceLeaf

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric InnerProductSpace Manifold
open scoped Topology Manifold ContDiff RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- A nonnegative physical height on an actual regular leaf is either positive
everywhere or identically zero. Local harmonicity is used in the real
isothermal parameters, with no global orientability requirement. -/
theorem SecondaryBlowdownAtlas.intrinsicLeaf_affine_height_strong_minimum
    {s:PaperSurface}{centers:ℕ→s.carrier} {a:ℕ→ℝ} {l:Ultrafilter ℕ} {S L:Set E3}
    (A:SecondaryBlowdownAtlas s centers a l S L) {x:E3} (reg:x∈L\S)
    (T:E3→L[ℝ]ℝ) (o:E3) (nn:∀ p:IntrinsicSecondaryLeaf A x,0≤T (p.position-o)) :
    (∀ p:IntrinsicSecondaryLeaf A x,0<T (p.position-o)) ∨ ∀ p:IntrinsicSecondaryLeaf A x,T (p.position-o)=0 := by
  by_cases positive:∀ p:IntrinsicSecondaryLeaf A x,0<T (p.position-o)
  · exact Or.inl positive
  right
  push Not at positive
  obtain ⟨b,bb⟩:=positive
  have zb:T (b.position-o)=0:=le_antisymm bb (nn b)
  let _:=A.intrinsicLeafTopology reg
  let _:=A.intrinsicLeafChartedSpace reg
  let _:=A.intrinsicLeaf_pathConnected reg
  let h:=fun p:IntrinsicSecondaryLeaf A x=>-T (p.position-o)
  have harm (p:IntrinsicSecondaryLeaf A x):HarmonicAt (h ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p):=by
    let e:=chartAt ℂ p
    have data:=(A.intrinsicLeaf_chart_geometry reg e (chart_mem_atlas ℂ p)).2
    have spatial:=(physical_geometry_of_harmonic_immersion_chart e data (e.map_source (mem_chart_source ℂ p))).1
    have eq:h ∘ e.symm=fun z=> (-T) ((coordinateToEuclidean ∘ (IntrinsicSecondaryLeaf.cartesian A ∘ e.symm)) z - o):=by
      funext z
      change -T ((e.symm z).position-o)= -T (coordinateToEuclidean (WithLp.ofLp (e.symm z).position)-o)
      exact congrArg (fun y:E3=> -T (y-o)) (surfaceEuclidean_toCartesian _).symm
    rw [show chartAt ℂ p=e from rfl,eq]
    exact (spatial.sub (harmonicAt_const (c:=o))).comp_CLM (-T)
  let e:=chartAt ℂ b
  have src:b∈e.source:=mem_chart_source ℂ b
  have m:IsLocalMax (h ∘ e.symm) (e b):=by
    apply Eventually.of_forall
    intro z
    change -T ((e.symm z).position-o) ≤ -T ((e.symm (e b)).position-o)
    rw [e.left_inv src,zb]
    exact neg_le_neg (nn (e.symm z))
  have plateau:=harmonic_eventually_constant_at_local_max (harm b) m
  have seed:h=ᶠ[𝓝 b] 0:=by
    filter_upwards [e.open_source.mem_nhds src,(e.continuousAt src).eventually plateau] with q hq val
    change h (e.symm (e q))=h (e.symm (e b)) at val
    rw [e.left_inv hq,e.left_inv src] at val
    change h q=0
    exact val.trans (show h b=0 by change -T (b.position-o)=0; rw [zb,neg_zero])
  have all:=analytic_equation_continues_in_local_charts (f:=h)
    (fun p=>⟨chartAt ℂ p,mem_chart_source ℂ p,_root_.HarmonicAt.analyticAt (harm p)⟩) seed
  intro p
  exact neg_eq_zero.mp (all p)

/-- A real blowdown leaf in a closed halfspace through the puncture,
intrinsically proper in the punctured three-space, lies at one constant
height. Neither removability of the puncture nor completeness in the
unweighted physical metric is needed. -/
theorem SecondaryBlowdownAtlas.punctured_proper_halfspace_leaf_has_constant_height
    {s:PaperSurface}{centers:ℕ→s.carrier} {a:ℕ→ℝ} {l:Ultrafilter ℕ} {S L:Set E3}
    (A:SecondaryBlowdownAtlas s centers a l S L) {x:E3} (reg:x∈L \ S)
    (n:E3) (unit:‖n‖=1) (away:0∉A.leaf x) (half:∀ v∈A.leaf x,0≤⟪v,n⟫)
    (shell:letI:=A.intrinsicLeafTopology reg
      ∀ a>0,∀ b:ℝ,IsCompact {q:IntrinsicSecondaryLeaf A x|a≤‖q.position‖ ∧ ‖q.position‖≤b}):
    ∃ d:ℝ,∀ v∈A.leaf x,⟪v,n⟫=d:=by
  let _:=A.intrinsicLeafTopology reg
  let _:=A.intrinsicLeafChartedSpace reg
  let _:=A.intrinsicLeaf_hausdorff reg
  obtain ⟨O,turn⟩:=exists_isometry_with_prescribed_third_coordinate n unit
  let X:=IntrinsicSecondaryLeaf.position (A:=A) (x:=x)
  let Y:=O ∘ X
  let p:IntrinsicSecondaryLeaf A x:=⟨x,A.mem_leaf_self x⟩
  have cY:Continuous Y:=O.continuous.comp (A.intrinsicLeaf_position_continuous reg)
  have nz(q:IntrinsicSecondaryLeaf A x):X q≠0:=fun eq=>away (eq ▸ q.mem_leaf)
  have rY(q:IntrinsicSecondaryLeaf A x):‖Y q‖=‖q.position‖:=O.norm_map _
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
      have eq:coordinateToEuclidean ∘ (IntrinsicSecondaryLeaf.cartesian A (x:=x) ∘ e.symm)=X ∘ e.symm:=by
        funext w
        exact surfaceEuclidean_toCartesian _
      rw [eq] at data
      exact rotated_physical_harmonic_conformal_immersion O data.1 data.2.1 data.2.2)
  let T:=innerSL ℝ n
  have eqT(v:E3):T v=⟪v,n⟫:=by change ⟪n,v⟫=⟪v,n⟫;exact real_inner_comm _ _
  have best(v:IntrinsicSecondaryLeaf A x):⟪q.position,n⟫≤⟪v.position,n⟫:=by
    rw [←turn q.position,←turn v.position]
    exact low v
  have nn(v:IntrinsicSecondaryLeaf A x):0≤T (v.position-q.position):=by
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
#print axioms TwoAxisHelicoid.Paper.SecondaryBlowdownAtlas.punctured_proper_halfspace_leaf_has_constant_height
