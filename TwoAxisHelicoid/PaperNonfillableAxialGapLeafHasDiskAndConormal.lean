import TwoAxisHelicoid.PaperTrueAxialGapLeavesContainAnInvariantInterval
import TwoAxisHelicoid.PaperNonfillableEndsHaveGlobalDiskGapLeaves
import TwoAxisHelicoid.PaperRegularLeafConormalData
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology RealInnerProductSpace Manifold ContDiff

/-- The real two-axis gap leaf through any nonsingular point of the
polar line has one global disk parameter, a spatial exact conormal, and
contains an open interval of the polar line. -/
theorem raw_nonfillable_axial_gap_leaf_has_disk_and_physical_primitive
    (s:PaperSurface) (horizontal:∀ t:ℝ, (![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀ t:ℝ, (![0,0,t]:Fin 3→ℝ)∈range s.position)
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    (shrinks:Tendsto a atTop (𝓝 0)) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular:∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ x∈L,∀ V∈𝓝 x,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ x∉L,∃ V∈𝓝 x,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    {M:Set E3}(hs:s.image=M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {CS:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N CS)
    (no:letI:=CS
      ¬∃T:ChartedSpace ℂ (OnePoint M),letI:=T
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M))
    {m:E3}(axis:m=e1 ∨ m=e3)(fp:IsFlatBlowdownPlane A m 0)
    (conf:∀z∈S,z=inner ℝ z m • m ∧ IsFlatBlowdownPlane A m (inner ℝ z m))
    {t:ℝ}(gap:t • m∉S):
    let x:=t • m
    let D:=A.leaf x
    trueMaterialAxisHalfTurn m '' D=D ∧ (∀ᶠ q in 𝓝 t,q • m∈D) ∧
    Nonempty (PhysicalLeafConormalData D) ∧ ∃W:ℂ→E3,W '' ball (0:ℂ) 1=D ∧
      ∀z∈ball (0:ℂ) 1,DifferentiableAt ℝ W z ∧ Injective (fderiv ℝ W z):=by
  intro x D
  obtain ⟨nc,un,orth⟩:=original_geometric_normal_in_physical_chart s hs normal
  obtain ⟨xr,inv,single,near,_⟩:=raw_axial_gap_point_has_invariant_single_leaf_and_axis_interval s horizontal vertical
    finer shrinks A blowup regular hits outside nc un orth axis fp conf gap
  have org:=paper_two_axis_blowdown_singular_origin s horizontal vertical a A.positive shrinks regular
  have dz:(0:E3)∉D:=fun zero=>(A.leaf_subset_regular xr zero).2 org
  have same:D\{0}=D:=by
    ext y
    refine ⟨fun h=>h.1,fun h=>⟨h,?_⟩⟩
    rintro rfl;exact dz h
  have data:=A.regular_single_leaf_has_exact_conormal finer regular hits outside xr _ nc un orth single shrinks
  change Nonempty (PhysicalLeafConormalData (D\{0})) at data
  rw [same] at data
  refine ⟨inv,near,data,?_⟩
  obtain ⟨n,J,_,_,zeroJ,area,all⟩:=raw_nonfillable_surface_has_global_disk_parameters_and_unbounded_gap_slices
    s a shrinks finer A blowup regular hits outside hs normal hS no
  have nz:inner ℝ n m≠0:=by
    intro per
    have equal:inner ℝ n x=0:=by change inner ℝ n (t • m)=0;rw [real_inner_smul_right,per,mul_zero]
    have mass:x∈areaConcentrationSet (s.rescaledPhysicalArea a) (l:Filter ℕ):=by
      rw [area];change inner ℝ n x∈J;rw [equal];exact zeroJ
    exact single x (A.mem_leaf_self x) (A.concentration_regular_implies_double_sheets nc un orth finer regular hits xr mass)
  obtain ⟨δ,dp,ax⟩:=Metric.mem_nhds_iff.mp near
  let q:=t+δ/2
  have qb:q∈ball t δ:=by rw [mem_ball,Real.dist_eq];dsimp [q];rw [add_sub_cancel_left,abs_of_pos (half_pos dp)];exact half_lt_self dp
  have vary:∃y∈D,inner ℝ n y≠inner ℝ n x:=by
    refine ⟨q • m,ax qb,?_⟩
    change inner ℝ n (q • m)≠inner ℝ n (t • m)
    rw [real_inner_smul_right,real_inner_smul_right]
    exact fun e=> (ne_of_gt (lt_add_of_pos_right t (half_pos dp))) (mul_right_cancel₀ nz e)
  obtain ⟨_,disk,_⟩:=all x xr vary
  let _:=A.intrinsicLeafTopology xr
  obtain ⟨h,W,agree,geo⟩:=disk
  refine ⟨W,?_,fun z hz=>⟨(geo z hz).1.1.differentiableAt (by norm_num),(geo z hz).2.2⟩⟩
  ext y
  constructor
  · rintro ⟨z,hz,rfl⟩
    let w:RiemannUnitDisk:=⟨z,hz⟩
    have eq:(h w).position=W z:=agree w
    rw [←eq];exact (h w).mem_leaf
  · intro hy
    obtain ⟨w,eq⟩:=h.surjective (⟨y,hy⟩:IntrinsicBlowdownLeaf A x)
    exact ⟨w,w.property,(agree w).symm.trans (congrArg IntrinsicBlowdownLeaf.position eq)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_nonfillable_axial_gap_leaf_has_disk_and_physical_primitive
