import TwoAxisHelicoid.PaperOriginalMarksAtOneFixedProjectionAndInUniformStrictHeightBandsHaveATrueSameUltrafilterInteriorLimit
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology
/-- An eventual Lipschitz bound and one convergent marked value suffice;
the uniform limit is obtained on the original filter. -/
theorem uniformly_lipschitz_material_tracks_from_a_convergent_seed_have_a_uniform_limit_on_the_same_ultrafilter
    {ι T E:Type*}[MetricSpace T][CompactSpace T][MetricSpace E][ProperSpace E]
    (l:Ultrafilter ι)(f:ι→T→E)(o:T){x:E}{C:ℝ}(cp:0≤C)
    (seed:Tendsto (fun i=>f i o) (l:Filter ι) (𝓝 x))
    (speed:∀ᶠ i in (l:Filter ι),∀u v:T,dist (f i u) (f i v)≤C*dist u v):
    ∃F:T→E,Continuous F ∧ F o=x ∧ (∀u v,dist (F u) (F v)≤C*dist u v) ∧
      (∀u,Tendsto (fun i=>f i u) (l:Filter ι) (𝓝 (F u))) ∧ TendstoUniformly f F (l:Filter ι) := by
  classical
  have atEach(u:T):∃v:E,Tendsto (fun i=>f i u) (l:Filter ι) (𝓝 v):=by
    have bounded:∀ᶠ i in (l:Filter ι),f i u∈closedBall x (C*dist u o+1):=by
      filter_upwards [speed,Metric.tendsto_nhds.mp seed 1 zero_lt_one] with i sp near
      exact mem_closedBall.mpr ((dist_triangle _ (f i o) x).trans (add_le_add (sp u o) near.le))
    obtain ⟨v,_,cv⟩:=(isCompact_closedBall x (C*dist u o+1)).ultrafilter_le_nhds' (l.map (fun i=>f i u)) bounded
    exact ⟨v,cv⟩
  choose F limit using atEach
  have spF(u v:T):dist (F u) (F v)≤C*dist u v:=le_of_tendsto ((limit u).dist (limit v)) (speed.mono fun _ sp=>sp u v)
  have cont:Continuous F:=(LipschitzWith.of_dist_le_mul (K:=⟨C,cp⟩) spF).continuous
  refine ⟨F,cont,tendsto_nhds_unique (limit o) seed,spF,limit,Metric.tendstoUniformly_iff.mpr ?_⟩
  intro ε ep
  let δ:=ε/(4*(C+1))
  have dp:0<δ:=div_pos ep (by positivity)
  have rel:δ*(4*(C+1))=ε:=div_mul_cancel₀ _ (by positivity)
  obtain ⟨t,cover⟩:=isCompact_univ.elim_finite_subcover (fun z:T=>ball z δ) (fun _=>isOpen_ball)
    (fun u _=>mem_iUnion.mpr ⟨u,mem_ball_self dp⟩)
  have finite:∀ᶠ i in (l:Filter ι),∀u∈t,dist (f i u) (F u)<ε/4:=
    (eventually_all_finset t).mpr (fun u _=>Metric.tendsto_nhds.mp (limit u) (ε/4) (by positivity))
  filter_upwards [speed,finite] with i sp near
  intro u
  obtain ⟨v,mem⟩:=mem_iUnion.mp (cover (mem_univ u))
  obtain ⟨vt,inside⟩:=mem_iUnion.mp mem
  have close:dist u v<δ:=inside
  have a:=sp u v
  have b:=spF u v
  have c:=near v vt
  have p:=mul_le_mul_of_nonneg_left close.le cp
  have tri:=dist_triangle (f i u) (f i v) (F v)
  have tri':=dist_triangle (f i u) (F v) (F u)
  rw [dist_comm (F v) (F u)] at tri'
  rw [dist_comm]
  nlinarith only [tri,tri',a,b,c,p,rel,dp,ep]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.uniformly_lipschitz_material_tracks_from_a_convergent_seed_have_a_uniform_limit_on_the_same_ultrafilter
