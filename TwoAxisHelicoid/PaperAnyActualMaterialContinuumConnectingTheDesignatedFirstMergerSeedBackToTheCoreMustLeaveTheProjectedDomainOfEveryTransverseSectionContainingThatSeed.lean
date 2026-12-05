import TwoAxisHelicoid.PaperTheExactInitiallyDetachedMaterialSeedOfAnyFirstMergerHasItsOwnUniformPositiveRadiusNormalProjectionDiskAcrossTheNormalizedOrigin
import TwoAxisHelicoid.PaperOneRegularPhysicalLiftForcesUniquenessOnTheEntireConnectedParameterSet
import TwoAxisHelicoid.PaperEveryStrictSignedNormalLatitudeOccursExactlyArbitrarilyFarOutOnAnyUnmarkedOriginalMinimalPuncturedTorus
import TwoAxisHelicoid.PaperExhaustionByDistinguishedBallComponents
import TwoAxisHelicoid.PaperUniformTrueEquatorialProjectionChartsLiftEverySmallComplexDisplacementAtEveryDistantMaterialRadius
import TwoAxisHelicoid.PaperGeometricUnitNormal
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace
/-- Any actual preconnected bridge from the designated seed to the core must leave
the projection domain of an original transverse section containing that seed. -/
theorem every_true_continuum_joining_the_designated_first_merger_seed_to_the_core_must_leave_the_projection_domain_of_each_transverse_section_through_that_same_seed
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:PhysicalFirstMergerSequence s core a)
    {N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){n:E3}(nu:‖n‖=1){b:ℝ}(bpos:0<b):
    let X:=coordinateToEuclidean ∘ s.position
    let Y:=fun i (q:s.carrier)=>a i • X q
    let P:=concentrationPlaneProjection nu
    ∀ᶠ i:ℕ in atTop,∀H:Set ℂ,ball 0 b⊆H→∀φ:ℂ→s.carrier,ContinuousOn φ H →
      (∀z∈H,P (Y i (φ z))=z ∧ inner ℝ n (N (X (φ z)))≠0) →
      D.point i∈φ '' H →∀E:Set s.carrier,IsPreconnected E→core∈E→D.point i∈E→
        ∃q∈E,P (Y i q)∉H := by
  intro X Y P
  have raw : IsEmbeddedMinimalPuncturedTorus s.image := ⟨s,rfl⟩
  obtain ⟨T,hT⟩:=geometric_unit_normal_has_induced_atlas raw normal
  obtain ⟨q,qe⟩:=(every_signed_interior_latitude_is_realized_exactly_at_infinity_on_every_unmarked_original_minimal_punctured_torus raw normal hT n nu 0 (by constructor <;> norm_num)).exists
  obtain ⟨q₀,qeq⟩:=q.property
  have perpendicular : inner ℝ n (N (X q₀))=0 := by change X q₀=(q:E3) at qeq;rw [qeq];exact qe
  let _:=punctured_torus_is_path_connected s.modelTorus
  let _ : PathConnectedSpace s.carrier:=s.topologicalType.symm.pathConnectedSpace
  let _ : LocallyConnectedSpace s.carrier:=ChartedSpace.locallyConnectedSpace ℂ _
  let _ : T2Space s.carrier:=s.closedEmbedding.isEmbedding.t2Space
  have xc : Continuous X:=coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous
  obtain ⟨B,bp,catchall⟩:=compact_set_eventually_in_distinguished_ball_component X xc core (isCompact_singleton (x:=q₀))
  obtain ⟨nc,unit,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  have loc:=(the_original_physical_projection_is_a_local_homeomorphism_everywhere_its_normal_is_transverse s (N ∘ X) nc unit orth nu).2
  filter_upwards [D.shrinks.eventually_lt_const (show 0<b/B by positivity)] with i small
  let U:=connectedComponentIn ((Y i) ⁻¹' ball 0 b) core
  have ap:=D.positive i
  have scale (q:s.carrier) : ‖Y i q‖=a i*‖X q‖:=by simp only [Y,norm_smul,Real.norm_of_nonneg ap.le]
  have balls : X ⁻¹' ball 0 (b/(a i))=(Y i) ⁻¹' ball 0 b := by
    ext q
    change dist (X q) 0<b/(a i) ↔ dist (Y i q) 0<b
    rw [dist_zero_right,dist_zero_right,scale,lt_div_iff₀ ap,mul_comm]
  have big : B≤b/(a i) := (le_div_iff₀ ap).mpr (by have h:=(lt_div_iff₀ bp).mp small;linarith only [mul_comm (a i) B,h])
  have qmem : q₀∈U := by dsimp only [U];rw [←balls];exact catchall _ big (mem_singleton q₀)
  rintro H innerB φ cont graph ⟨z,zroom,atp⟩ E pre ce se
  by_contra! confined
  let V:=E∪U
  have cU:core∈U:=mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp ⟨q₀,qmem⟩)
  have con:IsPreconnected V:=pre.union core ce cU isPreconnected_connectedComponentIn
  have seed:D.point i∈V:=Or.inl se
  let Z := fun v:V=>P (Y i v.val)
  have Zc : Continuous Z := P.continuous.comp ((xc.const_smul (a i)).comp continuous_subtype_val)
  have zin(v:V):Z v∈H:=by
    rcases v.property with e|u
    · exact confined _ e
    · apply innerB
      apply mem_ball_zero_iff.mpr
      exact ((concentrationPlaneProjection_properties nu).2.2.1 _).trans_lt (mem_ball_zero_iff.mp (connectedComponentIn_subset _ core u))
  let _ : PreconnectedSpace V:=isPreconnected_iff_preconnectedSpace.mp con
  let f:C(V,s.carrier):=⟨φ ∘ Z,continuousOn_univ.mp (cont.comp Zc.continuousOn (fun v _=>zin v))⟩
  let g:C(V,s.carrier):=⟨Subtype.val,continuous_subtype_val⟩
  have same(v:V):P (X (f v))=P (X (g v)):=by
    have h: P (Y i (f v))=P (Y i (g v)) := (graph (Z v) (zin v)).1
    change P (a i • X (f v))=P (a i • X (g v)) at h
    simp only [map_smul] at h
    exact (smul_right_injective ℂ ap.ne') h
  let seedV:V:=⟨D.point i,seed⟩
  have vz : Z seedV=z := by change P (Y i (D.point i))=z;rw [←atp];exact (graph z zroom).1
  have start:f seedV=g seedV := by change φ (Z seedV)=D.point i;rw [vz,atp]
  have agree:=one_regular_lift_determines_every_other_lift_on_a_connected_parameter_space (P ∘ X) loc f g (fun v=>(graph _ (zin v)).2) same seedV start
  let v:V:=⟨q₀,Or.inr qmem⟩
  have nz : inner ℝ n (N (X (f v)))≠0 := (graph _ (zin v)).2
  rw [agree] at nz
  exact nz perpendicular
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_true_continuum_joining_the_designated_first_merger_seed_to_the_core_must_leave_the_projection_domain_of_each_transverse_section_through_that_same_seed

