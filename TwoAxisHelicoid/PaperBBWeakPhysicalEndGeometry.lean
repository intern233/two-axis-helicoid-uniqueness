import TwoAxisHelicoid.PaperBBVerticalMeasuredGauss
import TwoAxisHelicoid.PaperBBGeometryToCompactModel
import TwoAxisHelicoid.PlacedHelicoidFrame

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric Topology
open scoped Topology Manifold ContDiff

/-- Raw-height and local Gauss measurements sufficient in the vertical-axis
case. A single global logarithm on a possibly thick annulus is absent:
the two real separators are measured by the normal, and only the positive
half-plane needs its exponential normalization. -/
structure BBLocalPhysicalGeometry (r ρ R : ℝ) (W : ℂ→ℂ) (Y : ℂ→Fin 3→ℝ) where
  cutoff : ℝ
  highHeight : ℝ
  positive : 0<cutoff
  height_injective : InjOn W {z : ℂ | r<‖z‖ ∧ ‖z‖<R}
  pos : BBClosedGaussPatch (BBClosedRoundTail r ρ) (fun z=>W z.val)
  neg : BBClosedGaussPatch (BBClosedRoundTail r ρ) (fun z=>W z.val)
  pos_separator : ∀ x : BBClosedRoundTail r ρ,pos.separator x=Real.log ‖immersionGaussMap Y x.val‖-cutoff
  neg_separator : ∀ x : BBClosedRoundTail r ρ,neg.separator x= -Real.log ‖immersionGaussMap Y x.val‖-cutoff
  measured : ∀ z : ℂ,0≤z.re → immersionGaussMap Y (pos.param z).val=exp (z+(cutoff:ℂ))
  tail : ∀ d : ℝ,∃ K : Set (BBClosedRoundTail r ρ),IsCompact K ∧
    ∀ x : BBClosedRoundTail r ρ,(W x.val).re=d → x∉K → cutoff < |Real.log ‖immersionGaussMap Y x.val‖|
  crossing : ∀ d : ℝ, highHeight < |d| → ∃ A : Set (BBClosedRoundTail r ρ),IsPreconnected A ∧
    (∀ x∈A,(W x.val).re=d) ∧ (∃ p∈A,cutoff<Real.log ‖immersionGaussMap Y p.val‖) ∧
    (∃ q∈A,Real.log ‖immersionGaussMap Y q.val‖< -cutoff)
  limbs : ∀ d : ℝ,Nonempty (BBHorizontalLevelArms (BBClosedRoundTail r ρ) (fun z=>W z.val) d)

theorem bb_compact_model_from_local_gauss_geometry {M : Type} [TopologicalSpace M]
    [T2Space M] [PreconnectedSpace M] [NoncompactSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ,ℂ) ω M]
    {X : M→Fin 3→ℝ} (closed : IsClosedEmbedding X)
    (charts : ∀ e∈atlas ℂ M,HarmonicImmersionChart X e) (axis : ∀ t : ℝ, (![0,0,t] : Fin 3→ℝ)∈Set.range X)
    (c : OpenPartialHomeomorph M ℂ) {r ρ R U b : ℝ} (hr : 0≤r) (lt : r<ρ) (small : ρ<R) (inside : R≤U)
    (chart : c∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M) (core : IsCompact c.sourceᶜ)
    (target : c.target={z : ℂ | r<‖z‖ ∧ ‖z‖<U}) (lim : Tendsto (fun x=>‖c x‖) (cocompact M) (𝓝 r))
    {W : ℂ→ℂ} (an : AnalyticOnNhd ℂ W {z : ℂ | r<‖z‖ ∧ ‖z‖<R})
    (height : ∀ z : ℂ,r<‖z‖ → ‖z‖<ρ → X (c.symm z) 2=(W z).re+b)
    (G : BBLocalPhysicalGeometry r ρ R W (X ∘ c.symm)) :
    r=0 ∧ Nonempty (CompactDoublePoleModel X) := by
  have heightPole := bb_round_height_poles_of_gauss_geometry (H:=G.highHeight) hr lt small an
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
  obtain ⟨r0,mw,_,md,od⟩ := data
  subst r
  have radius := lt.trans (small.trans_le inside)
  have ext : c.target=ball (0:ℂ) U \ {0} := by
    rw [target]
    ext z
    change (0<‖z‖ ∧ ‖z‖<U) ↔ dist z 0<U ∧ z≠0
    rw [dist_zero_right,norm_pos_iff]
    exact and_comm
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace ℂ M
  let E := puncturedComplexEndOfChart c radius ext core (tendsto_zero_iff_norm_tendsto_zero.mpr lim)
  have realHeight : ∀ᶠ z in 𝓝[≠] (0:ℂ), X (E.coord.symm z) 2=(W z).re+b := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) lt)] with z hn hz
    exact height z (norm_pos_iff.mpr hn) (mem_ball_zero_iff.mp hz)
  have diff := mw.eventually_analyticAt.mono fun _ h=>h.differentiableAt
  have ⟨mh,oh⟩ := actual_height_double_pole_of_holomorphic_real_part (X ∘ E.coord.symm) W b realHeight
    diff md (by simpa using od)
  have ne := (meromorphicOrderAt_ne_top_iff_eventually_ne_zero mh).mp (by rw [oh]; norm_num)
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
  obtain ⟨mg,og⟩ := vertical_axis_local_gauss_patch_gives_double_pole X closed charts axis E chart ne
    lt G.pos.param G.pos.closed_param G.measured cover
  have same : (HelicoidSpatialFrame.standard.homeo ∘ X) ∘ E.coord.symm=X ∘ E.coord.symm := by
    funext z
    exact HelicoidSpatialFrame.standard_apply _
  exact ⟨rfl,compactDoublePoles_of_measured_height_and_gauss charts HelicoidSpatialFrame.standard E chart W b
    (by filter_upwards [realHeight] with z h; rw [HelicoidSpatialFrame.standard_apply]; exact h)
    diff md (by simpa using od) (same ▸ mg) (same ▸ og)⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.bb_compact_model_from_local_gauss_geometry
