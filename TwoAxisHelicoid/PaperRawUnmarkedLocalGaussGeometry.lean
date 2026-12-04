import TwoAxisHelicoid.PaperBBWeakPhysicalEndGeometry
import TwoAxisHelicoid.PaperActualHeightSimplePoleGaussLog
import TwoAxisHelicoid.PhysicalHeightConjugate

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric Topology
open scoped Topology Manifold ContDiff

/-- On a raw embedded minimal punctured torus the two locally measured Gauss
patches and the physical level conditions determine both poles. Proper
embeddedness supplies the logarithm once the same end has a simple height
pole. The construction therefore works without a straight line in the surface
and without a single-valued logarithm on the initial annulus. -/
theorem paper_raw_unmarked_bb_local_geometry_to_compact_model {M : Set E3}
    (hM : IsEmbeddedMinimalPuncturedTorus M) {N : E3→E3} (normal : IsGeometricUnitNormalField M N) :
    ∃ S : ChartedSpace ℂ M, IsComplexStructureOf M N S ∧
      letI := S
      ∃ (c : OpenPartialHomeomorph M ℂ) (r t U : ℝ) (Z : M→ℂ), 0≤r ∧ r<t ∧ t≤U ∧
        c∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M ∧ IsCompact c.sourceᶜ ∧
        c.target={z : ℂ | r<‖z‖ ∧ ‖z‖<U} ∧ Tendsto (fun x=>‖c x‖) (cocompact M) (𝓝 r) ∧
        (∀ z : ℂ,r<‖z‖ → ‖z‖<t → (Z (c.symm z)).re=(c.symm z:E3) 2 ∧
          HasDerivAt (Z ∘ c.symm) (paperChartHeight N c z) z) ∧
        ∀ ρ R : ℝ,r<ρ → ρ<R → R≤t →
          BBLocalPhysicalGeometry r ρ R (Z ∘ c.symm) ((fun x:M=>WithLp.ofLp (x:E3)) ∘ c.symm) →
          r=0 ∧ Nonempty (CompactDoublePoleModel (fun x:M=>WithLp.ofLp (x:E3))) := by
  obtain ⟨S,hS,data⟩ := paper_raw_round_collar_with_height_primitive hM normal
  let _ := S
  let _ := hS.1
  obtain ⟨c,r,t,U,Z,hr,rt,tu,hAtlas,core,target,lim,hz⟩ := data
  refine ⟨S,hS,c,r,t,U,Z,hr,rt,tu,hAtlas,core,target,lim,hz,?_⟩
  intro ρ R lt sub rr G
  let X := fun x:M=>WithLp.ofLp (x:E3)
  obtain ⟨surf,hs⟩ := hM
  let emb := surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp surf.closedEmbedding
  let j : surf.carrier ≃ₜ M := emb.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hs)
  let top := j.symm.trans surf.topologicalType
  let _ := punctured_torus_is_path_connected surf.modelTorus
  let _ : ConnectedSpace M := top.symm.surjective.connectedSpace top.symm.continuous
  let _ := punctured_complex_curve_noncompact (0:PeriodTorus surf.modelTorus)
  let _ : NoncompactSpace M := ⟨fun h => noncompact_univ (PuncturedPeriodTorus surf.modelTorus) (by
    simpa only [image_univ,top.surjective.range_eq] using h.image top.continuous)⟩
  have charts : ∀ e∈atlas ℂ M,HarmonicImmersionChart X e := by
    intro e he z hz
    obtain ⟨re,ha⟩ := paper_induced_atlas_harmonic ⟨surf,hs⟩ hS normal.continuous normal.unit e he
    exact ⟨fun i => (ha z hz).1.comp_CLM (ContinuousLinearMap.proj i),(ha z hz).2,(re z hz).2⟩
  have op : IsOpen {z : ℂ | r<‖z‖ ∧ ‖z‖<R} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have df : DifferentiableOn ℂ (Z ∘ c.symm) {z : ℂ | r<‖z‖ ∧ ‖z‖<R} :=
    fun z h=>(hz z h.1 (h.2.trans_le rr)).2.differentiableAt.differentiableWithinAt
  have an : AnalyticOnNhd ℂ (Z ∘ c.symm) {z : ℂ | r<‖z‖ ∧ ‖z‖<R} :=
    fun z h=>df.analyticAt (op.mem_nhds h)

  let W := Z ∘ c.symm
  have height (z : ℂ) (rz : r < ‖z‖) (zr : ‖z‖ < ρ) :
      X (c.symm z) 2 = (W z).re := (hz z rz ((zr.trans sub).trans_le rr)).1.symm
  have heightPole := bb_round_height_poles_of_gauss_geometry (H:=G.highHeight) hr lt sub an
    G.height_injective G.pos G.neg
  have data : r=0 ∧ MeromorphicAt W 0 ∧ meromorphicOrderAt W 0=((-1:ℤ):WithTop ℤ) ∧
      MeromorphicAt (deriv W) 0 ∧ meromorphicOrderAt (deriv W) 0=((-2:ℤ):WithTop ℤ) := by
    refine heightPole ?_ ?_ ?_ G.limbs
    · rw [G.pos.closed_image,G.neg.closed_image]
      apply Set.disjoint_left.mpr
      intro x hx hy
      change 0≤G.pos.separator x at hx
      change 0≤G.neg.separator x at hy
      rw [G.pos_separator] at hx
      rw [G.neg_separator] at hy
      linarith [G.positive]
    · intro d
      obtain ⟨K,ck,ends⟩ := G.tail d
      refine ⟨K,ck,?_⟩
      intro x eq out
      rw [G.pos_separator,G.neg_separator]
      rcases lt_abs.mp (ends x eq out) with h|h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    · intro d hd
      obtain ⟨A,co,level,⟨p,hp,ep⟩,⟨q,hq,eq⟩⟩ := G.crossing d hd
      exact ⟨A,co,level,⟨p,hp,by rw [G.pos_separator]; linarith⟩,⟨q,hq,by rw [G.neg_separator]; linarith⟩⟩
  obtain ⟨r0,mw,ow,md,od⟩ := data
  subst r
  have radius := lt.trans (sub.trans_le (rr.trans tu))
  have ext : c.target=ball (0:ℂ) U \ {0} := by
    rw [target]
    ext z
    change (0<‖z‖ ∧ ‖z‖<U) ↔ dist z 0<U ∧ z≠0
    rw [dist_zero_right,norm_pos_iff]
    exact and_comm
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace ℂ M
  let E := puncturedComplexEndOfChart c radius ext core (tendsto_zero_iff_norm_tendsto_zero.mpr lim)
  have realHeight : ∀ᶠ z in 𝓝[≠] (0:ℂ), X (E.coord.symm z) 2=(W z).re := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) lt)] with z hn hz
    exact height z (norm_pos_iff.mpr hn) (mem_ball_zero_iff.mp hz)
  have diff := mw.eventually_analyticAt.mono fun _ h=>h.differentiableAt
  have cover (x : BBClosedRoundTail 0 ρ) (big : Real.exp G.cutoff≤‖immersionGaussMap (X ∘ c.symm) x.val‖) :
      ∃ z : ℂ,0≤z.re ∧ G.pos.param z=x := by
    have l := Real.log_le_log (Real.exp_pos _) big
    rw [Real.log_exp] at l
    have h : x∈G.pos.param '' {z : ℂ | 0≤z.re} := by
      rw [G.pos.closed_image]
      change 0≤G.pos.separator x
      rw [G.pos_separator]
      linarith
    exact h

  have logg := raw_unmarked_simple_height_pole_gives_gauss_log ⟨surf,hs⟩ normal hS E hAtlas
    W mw ow (realHeight.mono fun _ h => h.symm)
  obtain ⟨mg,og⟩ := measured_gauss_double_pole_from_local_patch lt logg G.pos.param
    G.pos.closed_param G.measured cover
  have same : (HelicoidSpatialFrame.standard.homeo ∘ X) ∘ E.coord.symm = X ∘ E.coord.symm := by
    funext z
    exact HelicoidSpatialFrame.standard_apply _
  exact ⟨rfl,compactDoublePoles_of_measured_height_and_gauss charts HelicoidSpatialFrame.standard E
    hAtlas W 0 (by filter_upwards [realHeight] with z h; rw [HelicoidSpatialFrame.standard_apply,add_zero]; exact h)
    diff md (by simpa using od) (same ▸ mg) (same ▸ og)⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_raw_unmarked_bb_local_geometry_to_compact_model
