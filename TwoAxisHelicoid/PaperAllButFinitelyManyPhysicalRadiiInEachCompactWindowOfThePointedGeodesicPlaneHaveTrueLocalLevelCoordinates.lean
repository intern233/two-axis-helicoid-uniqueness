import TwoAxisHelicoid.PaperTheActualAnalyticDisksOnAPointedGeodesicPlaneHaveIdenticalSpatialGermsAtEveryRepeatedValue
import TwoAxisHelicoid.PaperMaterialHarmonicRadiusHasLocallyFiniteCriticalValuesAndSaddles
import TwoAxisHelicoid.PaperEveryNonzeroRealAnalyticPlanarDifferentialHasAnActualAnalyticSubmersionCoordinate
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- A local planar parameter in which the actual squared Euclidean radius is the real coordinate. -/
def HasPointedPhysicalRadiusCoordinate (F:ℂ→E3)(u:ℂ):Prop:=
  ∃e:OpenPartialHomeomorph ℂ ℂ,u∈e.source ∧ ∀z∈e.source,(e z).re=‖F z‖^2

private theorem transfer_physical_radius_coordinate {D:Set ℂ}(op:IsOpen D)(g:C(D,ℂ))(eg:IsOpenEmbedding g)
    (F:ℂ→E3)(h:ℂ→ℝ)(factor:∀x:D,h x=‖F (g x)‖^2)(x:D)
    (e:OpenPartialHomeomorph ℂ ℂ)(xs:(x:ℂ)∈e.source)(real:∀z,(e z).re=h z):
    HasPointedPhysicalRadiusCoordinate F (g x):=by
  let _ :Nonempty D:=⟨x⟩
  let t:=eg.toOpenPartialHomeomorph g
  let j:=op.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val:D→ℂ)
  let k:=t.symm.trans (j.trans e)
  have sx:x∈t.source:=mem_univ x
  have tx:t x∈t.symm.source:=t.map_source sx
  have src:t x∈k.source:=by
    refine ⟨tx,?_⟩
    change t.symm (t x)∈(j.trans e).source
    rw [t.left_inv sx]
    exact ⟨mem_univ x,xs⟩
  refine ⟨k,src,?_⟩
  intro w hw
  have right:g (t.symm w)=w:=t.right_inv hw.1
  exact (real ((t.symm w):ℂ)).trans ((factor (t.symm w)).trans (congrArg (fun z=>‖F z‖^2) right))

/-- Actual harmonic immersion charts force the bad squared radius to be locally unique even
after passing to the geodesic plane's continuous parametrization. -/
theorem CenteredOriginalPlaneCharts.locally_only_one_exceptional_physical_radius {s:PaperSurface}{q:ℕ→s.carrier}
    {b:ℕ→ℝ}{l:Ultrafilter ℕ}{F:ℂ→E3}(A:CenteredOriginalPlaneCharts s q b l F)(u:ℂ):
    ∀ᶠ v in 𝓝 u,¬HasPointedPhysicalRadiusCoordinate F v→‖F v‖^2=‖F u‖^2:=by
  let Q:=A.disk u
  let D:=ball (0:ℂ) (A.radius u)
  let G:=A.parameter u
  let f:=fun z=>‖coordinateToEuclidean (Q.position z)‖^2
  let p:D:=⟨0,mem_ball_self (A.positive u)⟩
  have atlas(z:ℂ)(hz:z∈ball (0:ℂ) Q.radius):AnalyticAt ℝ f z ∧
      (0<planePartial 1 (planePartial 1 f) z ∨ 0<planePartial Complex.I (planePartial Complex.I f) z):=
    positive_transverse_squared_radius_in_genuine_harmonic_chart (fun j=>(Q.harmonic z hz).comp_CLM (ContinuousLinearMap.proj j)) (Q.regular z hz)
  have at0:=atlas 0 (mem_ball_self Q.positive)
  have critical:=planar_transverse_analytic_critical_values_and_nonminimum_isolation at0.1 at0.2
  have base:G p=u:=A.center u
  have eq:map G (𝓝 p)=𝓝 u:=by rw [(A.open_embedding u).map_nhds_eq];exact congrArg _ base
  rw [←eq]
  change ∀ᶠ x in 𝓝 p,¬HasPointedPhysicalRadiusCoordinate F (G x)→‖F (G x)‖^2=‖F u‖^2
  have factor(x:D):f x=‖F (G x)‖^2:=congrArg (fun z=>‖z‖^2) (A.factor u x).symm
  have pull:∀ᶠ (x:D) in 𝓝 p,fderiv ℝ f (x:ℂ)=0→f x=f 0:=
    (show Tendsto (Subtype.val:D→ℂ) (𝓝 p) (𝓝 0) from continuous_subtype_val.continuousAt).eventually (critical.mono fun _ h bad=>(h bad).1)
  filter_upwards [pull] with x onlyAt no
  have bad:fderiv ℝ f (x:ℂ)=0:=by
    by_contra non
    have ix:x.1∈ball (0:ℂ) Q.radius:=ball_subset_ball (A.small u).le x.2
    obtain ⟨e,st,law,_⟩:=a_nonzero_real_analytic_scalar_differential_gives_a_true_planar_analytic_coordinate (atlas _ ix).1 non
    exact no (transfer_physical_radius_coordinate isOpen_ball G (A.open_embedding u) F f factor x e st law)
  exact (factor x).symm.trans ((onlyAt bad).trans ((factor p).trans (congrArg (fun z=>‖F z‖^2) base)))

/-- In any compact physical window of a proper pointed geodesic plane, only finitely many
actual radii fail to be a regular coordinate at some parameter point of their entire level. -/
theorem CenteredOriginalPlaneCharts.finitely_many_exceptional_radii_on_compact_windows {s:PaperSurface}{q:ℕ→s.carrier}
    {b:ℕ→ℝ}{l:Ultrafilter ℕ}{F:ℂ→E3}(A:CenteredOriginalPlaneCharts s q b l F)(proper:IsProperMap F)(R:ℝ):
    {r:ℝ|r≤R ∧ ∃u:ℂ,‖F u‖=r ∧ ¬HasPointedPhysicalRadiusCoordinate F u}.Finite:=by
  classical
  let K:=F ⁻¹' closedBall 0 R
  have kc:IsCompact K:=proper.isCompact_preimage (isCompact_closedBall _ _)
  choose O sub op inside using fun p:K=>_root_.mem_nhds_iff.mp (A.locally_only_one_exceptional_physical_radius p)
  have cover:K⊆⋃p:K,O p:=fun p pk=>mem_iUnion.mpr ⟨⟨p,pk⟩,inside _⟩
  obtain ⟨S,big⟩:=kc.elim_finite_subcover O op cover
  let bad:=fun p:K=>‖F p‖
  apply (S.finite_toSet.image bad).subset
  rintro r ⟨rr,u,rfl,no⟩
  have uk:u∈K:=mem_closedBall_zero_iff.mpr rr
  obtain ⟨p,ip,io⟩:=mem_iUnion₂.mp (big uk)
  have eq:‖F u‖^2=‖F p‖^2:=sub p io no
  exact ⟨p,ip,(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp eq.symm⟩

theorem CenteredOriginalPlaneCharts.every_positive_radius_interval_has_a_regular_compact_physical_section {s:PaperSurface}{q:ℕ→s.carrier}
    {b:ℕ→ℝ}{l:Ultrafilter ℕ}{F:ℂ→E3}(A:CenteredOriginalPlaneCharts s q b l F)(proper:IsProperMap F)
    {s₁ s₂:ℝ}(sub:s₁<s₂):
    ∃r∈Ioo s₁ s₂,IsCompact (F ⁻¹' sphere (0:E3) r) ∧
      ∀u:ℂ,‖F u‖=r→∃e:OpenPartialHomeomorph ℂ ℂ,u∈e.source ∧ ∀z∈e.source,(e z).re=‖F z‖^2:=by
  obtain ⟨r,interval,off⟩:=(Ioo_infinite sub).exists_notMem_finite (A.finitely_many_exceptional_radii_on_compact_windows proper s₂)
  refine ⟨r,interval,proper.isCompact_preimage (isCompact_sphere _ _),?_⟩
  intro u eq
  by_contra no
  exact off ⟨interval.2.le,u,eq,no⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.CenteredOriginalPlaneCharts.locally_only_one_exceptional_physical_radius
#print axioms TwoAxisHelicoid.Paper.CenteredOriginalPlaneCharts.finitely_many_exceptional_radii_on_compact_windows
#print axioms TwoAxisHelicoid.Paper.CenteredOriginalPlaneCharts.every_positive_radius_interval_has_a_regular_compact_physical_section
