import TwoAxisHelicoid.PaperTheActualAnalyticDisksOnAPointedGeodesicPlaneHaveIdenticalSpatialGermsAtEveryRepeatedValue
import TwoAxisHelicoid.HarmonicLocalMaximum
import TwoAxisHelicoid.PaperABilipschitzDiskWhoseImageHasConstantPhysicalHeightCoversAnEntireHorizontalDiskWithRadiusGivenByItsBoundaryChords

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff

/-- A genuine germ from the same translated original sequence has the
specified constant normal height at this physical point. -/
def HasCenteredOriginalFlatGerm (s:PaperSurface)(q:ℕ→s.carrier)(b:ℕ→ℝ)(l:Ultrafilter ℕ)
    (n:E3)(h:ℝ)(x:E3) : Prop :=
  ∃Q:CenteredOriginalLimitDisk s q b l,∃u∈ball (0:ℂ) Q.radius,
    coordinateToEuclidean (Q.position u)=x ∧
    ∀ᶠ z in 𝓝 u,inner ℝ n (coordinateToEuclidean (Q.position z))=h

theorem CenteredOriginalLimitDisk.a_local_height_extremum_gives_an_actual_planar_germ
    {s:PaperSurface}{q:ℕ→s.carrier}{b:ℕ→ℝ}{l:Ultrafilter ℕ}
    (Q:CenteredOriginalLimitDisk s q b l)(n:E3){u:ℂ}(inside:u∈ball (0:ℂ) Q.radius) :
    let H:=fun z=>inner ℝ n (coordinateToEuclidean (Q.position z))
    IsLocalMin H u ∨ IsLocalMax H u →
    HasCenteredOriginalFlatGerm s q b l n (H u) (coordinateToEuclidean (Q.position u)) := by
  let T:=(innerSL ℝ n).comp coordinateToEuclidean
  intro H extre
  have harm:HarmonicAt H u:=(Q.harmonic u inside).comp_CLM T
  refine ⟨Q,u,inside,rfl,?_⟩
  rcases extre with lower|upper
  · have m:IsLocalMax (-H) u:=by
      filter_upwards [lower] with z hz
      exact neg_le_neg hz
    exact (harmonic_eventually_constant_at_local_max harm.neg m).mono fun z eq=>neg_inj.mp eq
  · exact harmonic_eventually_constant_at_local_max harm upper

/-- The common-index analytic germ identity continues an affine
equation across any other regular disk meeting the same material limit. -/
theorem CenteredOriginalLimitDisk.a_genuine_planar_germ_at_one_of_its_values_fills_the_whole_disk
    {s:PaperSurface}{q:ℕ→s.carrier}{b:ℕ→ℝ}{l:Ultrafilter ℕ}(bp:∀i,0<b i)
    (Q:CenteredOriginalLimitDisk s q b l)(n:E3)(h:ℝ){u:ℂ}(inside:u∈ball (0:ℂ) Q.radius)
    (flat:HasCenteredOriginalFlatGerm s q b l n h (coordinateToEuclidean (Q.position u))) :
    ∀z∈ball (0:ℂ) Q.radius,inner ℝ n (coordinateToEuclidean (Q.position z))=h := by
  obtain ⟨P,v,iv,same,germ⟩:=flat
  have eq:P.position v=Q.position u:=surfaceCartesianEquiv.symm.injective same
  let T:=(innerSL ℝ n).comp coordinateToEuclidean
  have old:{w:Fin 3→ℝ|T w=h}∈map P.position (𝓝 v):=germ
  have share:=P.equal_spatial_germs bp Q iv inside eq
  have new:(T ∘ Q.position)=ᶠ[𝓝 u] fun _=>h:=by
    change {w:Fin 3→ℝ|T w=h}∈map Q.position (𝓝 u)
    rwa [←share]
  have an:AnalyticOnNhd ℝ (T ∘ Q.position) (ball (0:ℂ) Q.radius):=fun z hz=>
    _root_.HarmonicAt.analyticAt ((Q.harmonic z hz).comp_CLM T)
  exact an.eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_const (v:=h)) (convex_ball _ _).isPreconnected inside new

/-- A true regular chart with a uniform rim distance carries the planar
germ to every point of the same physical horizontal disk. -/
theorem CenteredOriginalLimitDisk.a_genuine_flat_germ_extends_to_every_coplanar_point_inside_its_true_rim_chord
    {s:PaperSurface}{q:ℕ→s.carrier}{b:ℕ→ℝ}{l:Ultrafilter ℕ}(bp:∀i,0<b i)
    (Q:CenteredOriginalLimitDisk s q b l){n:E3}(un:‖n‖=1){h r d:ℝ}(rp:0<r)(rd:r<Q.radius)(dp:0<d)
    (inj:InjOn Q.position (ball 0 r))
    (rim:∀z∈sphere (0:ℂ) r,d≤dist (coordinateToEuclidean (Q.position z)) (coordinateToEuclidean (Q.position 0)))
    (flat:HasCenteredOriginalFlatGerm s q b l n h (coordinateToEuclidean (Q.position 0)))
    (y:E3)(level:inner ℝ n y=h)(close:dist y (coordinateToEuclidean (Q.position 0))<d):
    HasCenteredOriginalFlatGerm s q b l n h y := by
  let F:=coordinateToEuclidean ∘ Q.position
  have hs:=Q.a_genuine_planar_germ_at_one_of_its_values_fills_the_whole_disk bp n h (mem_ball_self Q.positive) flat
  have zero:=hs 0 (mem_ball_self Q.positive)
  have sub:=closedBall_subset_ball (x:=(0:ℂ)) rd
  have cf:ContinuousOn F (closedBall 0 r):=coordinateToEuclidean.continuous.comp_continuousOn (Q.analytic.continuousOn.mono sub)
  have ij:InjOn F (ball 0 r):=fun _ hu _ hv eq=>inj hu hv (surfaceCartesianEquiv.symm.injective eq)
  have cop:∀z∈closedBall (0:ℂ) r,inner ℝ (F z) n=inner ℝ (F 0) n:=by
    intro z hz
    exact (real_inner_comm n (F z)).trans ((hs z (sub hz)).trans (zero.symm.trans (real_inner_comm (F 0) n)))
  obtain ⟨v,inside,eq⟩:=a_constant_height_true_disk_covers_all_coplanar_points_inside_its_lower_rim_chord F un rp dp cf ij cop rim y
    ((real_inner_comm n y).trans (level.trans (zero.symm.trans (real_inner_comm (F 0) n)))) close
  have iv:=ball_subset_ball rd.le inside
  refine ⟨Q,v,iv,eq,?_⟩
  filter_upwards [isOpen_ball.mem_nhds iv] with z hz
  exact hs z hz

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.CenteredOriginalLimitDisk.a_local_height_extremum_gives_an_actual_planar_germ
#print axioms TwoAxisHelicoid.Paper.CenteredOriginalLimitDisk.a_genuine_flat_germ_extends_to_every_coplanar_point_inside_its_true_rim_chord
