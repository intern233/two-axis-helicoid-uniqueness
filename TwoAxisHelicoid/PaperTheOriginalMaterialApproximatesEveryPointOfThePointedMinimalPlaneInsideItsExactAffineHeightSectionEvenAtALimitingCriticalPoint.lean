import TwoAxisHelicoid.PaperOnlyFinitelyManyExactHeightsInAnyCompactIntervalCanForceASingleNontrivialRealAnalyticGaussEquationOnTheEntireSpatialSectionOfThePointedPlane
import TwoAxisHelicoid.PaperActualCenteredMinimalLimitChartsHaveUniformlyControlledOriginalRadialArcsInEverySpatialNeighborhood
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace
/-- Every point of a genuine pointed limiting plane is sampled by the original material on
its exact affine height, inside every prescribed spatial neighborhood. The level may contain
critical points of the limiting height. -/
theorem CenteredOriginalPlaneCharts.every_exact_affine_section_is_sampled_locally_on_its_own_exact_original_height
    {s:PaperSurface}{q:ℕ→s.carrier}{b:ℕ→ℝ}{l:Ultrafilter ℕ}{F:ℂ→E3}
    (A:CenteredOriginalPlaneCharts s q b l F)(T:E3→L[ℝ]ℝ)(surj:Surjective (T ∘ F))(u:ℂ){R:ℝ}(rp:0<R):
    let X:=coordinateToEuclidean ∘ s.position
    let Z:=fun i (v:s.carrier)=>b i • (X v-X (q i))
    ∀ᶠ i in (l:Filter ℕ),∃v:s.carrier,dist (Z i v) (F u)<R ∧ T (Z i v)=T (F u):=by
  intro X Z
  let Q:=A.disk u
  let D:=ball (0:ℂ) (A.radius u)
  let p:D:=⟨0,mem_ball_self (A.positive u)⟩
  let h:=T ∘ coordinateToEuclidean ∘ Q.position
  let h':=fun i (z:ℂ)=>T (Z i (Q.parameter i z))
  have zero:coordinateToEuclidean (Q.position 0)=F u:=(A.factor u p).symm.trans (congrArg F (A.center u))
  have val:h 0=T (F u):=congrArg T zero
  have id(i:ℕ)(v:s.carrier):coordinateToEuclidean (centeredCurvatureDilation s.position (q i) (b i) v)=Z i v:=by simp only [centeredCurvatureDilation,map_smul,map_sub,Z,X,comp_apply]
  have sample(z:ℂ)(hz:z∈ball 0 Q.radius):Tendsto (fun i=>h' i z) (l:Filter ℕ) (𝓝 (h z)):=by
    exact ((T.continuous.comp coordinateToEuclidean.continuous).continuousAt.tendsto.comp (Q.values.tendsto_at hz)).congr' (Eventually.of_forall (fun i=>congrArg T (id i _)))
  obtain ⟨d,_,dp,dr,_,win⟩:=Q.recentered_original_radial_subpaths_in_ball rp
  have sub:D⊆ball 0 Q.radius:=ball_subset_ball (A.small u).le
  have an:AnalyticOnNhd ℝ h D:=fun z hz=>(T.analyticAt _).comp ((coordinateToEuclidean.analyticAt _).comp (Q.analytic z (sub hz)))
  have hm:HarmonicAt h 0:=((Q.harmonic 0 (mem_ball_self Q.positive)).comp_CLM coordinateToEuclidean).comp_CLM T
  obtain ⟨⟨x,ix,low⟩,⟨y,iy,high⟩⟩:=A.every_actual_minimal_chart_of_a_height_surjective_pointed_plane_crosses_both_sides_of_its_center_height u T surj
  have nonconst:¬∀ᶠ t in 𝓝 (0:ℂ),h t=h 0:=by
    intro germ
    have same:=an.eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_const (v:=h 0)) (convex_ball _ _).isPreconnected p.property germ
    have eq:h x=T (F u):=(same ix).trans val
    exact (show h x<T (F u) from low).ne eq
  have lower:∃z∈ball (0:ℂ) d,h z<T (F u):=by
    by_contra! no
    have ext:IsLocalMax (-h) 0:=eventually_of_mem (ball_mem_nhds (0:ℂ) dp) (fun z hz=>by change -h z≤ -h 0;rw [val];exact neg_le_neg (no z hz))
    exact nonconst ((harmonic_eventually_constant_at_local_max hm.neg ext).mono fun _ h=>neg_injective h)
  have higher:∃z∈ball (0:ℂ) d,T (F u)<h z:=by
    by_contra! no
    have ext:IsLocalMax h 0:=eventually_of_mem (ball_mem_nhds (0:ℂ) dp) (fun z hz=>by rw [val];exact no z hz)
    exact nonconst (harmonic_eventually_constant_at_local_max hm ext)
  obtain ⟨a,ia,lo⟩:=lower
  obtain ⟨c,ic,hi⟩:=higher
  have into:ball (0:ℂ) d⊆ball 0 Q.radius:=ball_subset_ball dr.le
  filter_upwards [win,(sample a (into ia)).eventually_lt_const lo,(sample c (into ic)).eventually_const_lt hi] with i window below above
  have cont:ContinuousOn (h' i) (ball 0 d):=by
    intro z hz
    have ca:ContinuousWithinAt ((T ∘ coordinateToEuclidean) ∘ (centeredCurvatureDilation s.position (q i) (b i) ∘ Q.parameter i)) (ball 0 d) z:=((T.continuous.comp coordinateToEuclidean.continuous).continuousAt.comp (Q.differentiable i z (into hz)).continuousAt).continuousWithinAt
    have eq:(T ∘ coordinateToEuclidean ∘ (centeredCurvatureDilation s.position (q i) (b i) ∘ Q.parameter i))=h' i:=funext (fun z=>congrArg T (id i _))
    rw [← eq]
    exact ca
  obtain ⟨z,hz,e⟩:=(convex_ball (0:ℂ) d).isPreconnected.intermediate_value ia ic cont ⟨below.le,above.le⟩
  have good:coordinateToEuclidean (centeredCurvatureDilation s.position (q i) (b i) (Q.parameter i z))∈ball (coordinateToEuclidean (Q.position 0)) R:=by
    simpa only [one_smul] using (window z hz 1 (right_mem_Icc.mpr zero_le_one)).1
  rw [id,zero] at good
  exact ⟨Q.parameter i z,mem_ball.mp good,e⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.CenteredOriginalPlaneCharts.every_exact_affine_section_is_sampled_locally_on_its_own_exact_original_height
