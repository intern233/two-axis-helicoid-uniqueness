import TwoAxisHelicoid.PaperAUniformlyCoLipschitzProjectionOfOneGenuineNonflatCenteredDiskGivesTrueOriginalSectionsThroughItsOwnCentersSimultaneouslyConfinedToAnyOpenSetContainingItsCompactDisk
import TwoAxisHelicoid.PaperEveryTrueCenteredDiskBetweenTwoPuncturedSecondarySingularLevelsSufficientlyCloseAtItsCenterToEitherFaceHasAUniformlyThinnerProjectedDiskOnTheSameStrictSide
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology ContDiff

/-- Positive harmonic height supplies lower projected chords and the same
strict open band on an entire compact subdisk. The true original sections
therefore obey the two strict face inequalities everywhere, at every
sufficiently late material index. -/
theorem CenteredOriginalLimitDisk.near_either_face_of_a_strict_slab_its_own_original_projected_material_sections_remain_entirely_inside_the_prescribed_thin_open_band
    {s:PaperSurface}{p:ℕ→s.carrier}{b:ℕ→ℝ}{l:Ultrafilter ℕ}(Q:CenteredOriginalLimitDisk s p b l)
    (bp:∀i,0<b i){n:E3}(un:‖n‖=1){lo hi h d m ε:ℝ}(face:h=lo ∨ h=hi)(dp:0<d)(dr:d≤Q.radius/4)(mp:0 < m):
    let Y:=fun i=>centeredCurvatureDilation s.position (p i) (b i)
    let Z:=fun i=>coordinateToEuclidean ∘ Y i
    let F:=fun z=>coordinateToEuclidean (Q.position z)
    let H:=fun y:E3=>inner ℝ n y
    let P:=concentrationPlaneProjection un
    (∀v∈ball (0:ℂ) Q.radius,H (F v)∈Ioo lo hi) →
    (∀u∈closedBall (0:ℂ) d,∀v∈closedBall (0:ℂ) d,m*dist u v≤dist (F u) (F v)) →
    64*|H (F 0)-h|/Q.radius ≤ m/2 → 8*|H (F 0)-h|<ε →
    ∃a>0,∀ᶠ i in (l:Filter ℕ),∃g:ℂ→s.carrier,
      let z₀:=P (Z i (Q.parameter i 0))
      ContinuousOn g (ball z₀ (((m/2)/2)*d)) ∧ g z₀=Q.parameter i 0 ∧
      ∀z∈ball z₀ (((m/2)/2)*d),P (Z i (g z))=z ∧ H (Z i (g z))∈Ioo (lo+a) (hi-a) ∧ |H (Z i (g z))-h|<ε := by
  intro Y Z F H P band chord near fit
  have dR:d<Q.radius:=by linarith only [dr,Q.positive]
  have zR:(0:ℂ)∈ball 0 Q.radius:=mem_ball_self Q.positive
  have hh:HarmonicOnNhd (fun u=>H (F u)) (ball 0 Q.radius):=fun z hz=>(Q.harmonic z hz).comp_CLM ((innerSL ℝ n).comp coordinateToEuclidean)
  obtain ⟨g,harm,pos,total,chordEq⟩:
      ∃g:ℂ→ℝ,HarmonicOnNhd g (ball 0 Q.radius) ∧ (∀z∈ball (0:ℂ) Q.radius,0<g z) ∧
        (∀z∈ball (0:ℂ) Q.radius,|H (F z)-h|=g z) ∧
        ∀u∈ball (0:ℂ) Q.radius,∀v∈ball (0:ℂ) Q.radius,|H (F u)-H (F v)|=|g u-g v|:=by
    rcases face with facel|faceh
    · subst h
      refine ⟨fun z=>H (F z)-lo,fun z hz=>(hh z hz).sub (harmonicAt_const _),fun _ hz=>sub_pos.mpr (band _ hz).1,
        fun _ hz=>abs_of_pos (sub_pos.mpr (band _ hz).1),?_⟩
      intro u _ v _;rw [sub_sub_sub_cancel_right]
    · subst h
      refine ⟨fun z=>hi-H (F z),fun z hz=>(harmonicAt_const _).sub (hh z hz),fun _ hz=>sub_pos.mpr (band _ hz).2,?_,?_⟩
      · intro z hz;rw [abs_sub_comm];exact abs_of_pos (sub_pos.mpr (band _ hz).2)
      · intro u _ v _;rw [sub_sub_sub_cancel_left,abs_sub_comm]
  rw [total 0 zR] at near fit
  have limits:=positive_harmonic_disk_quarter_height_chords Q.positive harm pos
  have ch:Continuous H:=continuous_const.inner continuous_id
  let gmin:=fun z=>min (H (F z)-lo) (hi-H (F z))
  have cH:ContinuousOn (fun z=>H (F z)) (closedBall 0 d):=ch.comp_continuousOn ((coordinateToEuclidean.continuous.comp_continuousOn Q.analytic.continuousOn).mono (closedBall_subset_ball dR))
  have cg:ContinuousOn gmin (closedBall 0 d):=by
    dsimp only [gmin]
    exact ContinuousOn.inf (cH.sub continuousOn_const) (continuousOn_const.sub cH)
  obtain ⟨u,um,least⟩:=(isCompact_closedBall (0:ℂ) d).exists_isMinOn ⟨0,mem_closedBall_self dp.le⟩ cg
  let a:=gmin u/2
  have up:0<gmin u:=lt_min (sub_pos.mpr (band u (closedBall_subset_ball dR um)).1) (sub_pos.mpr (band u (closedBall_subset_ball dR um)).2)
  have ap:0<a:=half_pos up
  refine ⟨a,ap,?_⟩
  have guarded(z:ℂ)(hz:z∈closedBall 0 d):H (F z)∈Ioo (lo+a) (hi-a):=by
    have bd:gmin u≤gmin z:=least hz
    have one:=bd.trans (min_le_left (H (F z)-lo) (hi-H (F z)))
    have two:=bd.trans (min_le_right (H (F z)-lo) (hi-H (F z)))
    constructor <;> dsimp only [a] <;> linarith only [one,two,up]
  let U:={v:E3|H v∈Ioo (lo+a) (hi-a) ∧ |H v-h|<ε}
  have op:IsOpen U:=(isOpen_Ioo.preimage ch).inter (isOpen_lt (ch.sub continuous_const).abs continuous_const)
  have sub:closedBall (0:ℂ) d⊆ball 0 Q.radius:=closedBall_subset_ball dR
  apply Q.one_true_disk_with_a_lower_projected_chord_bound_supplies_original_sections_in_every_open_spatial_neighborhood_of_its_closed_subdisk bp un dp dR (half_pos mp) U op
  · intro z hz
    refine ⟨guarded z hz,?_⟩
    change |H (F z)-h|<ε
    rw [total z (sub hz)]
    exact (limits.1 z (closedBall_subset_closedBall dr hz)).trans_lt fit
  · intro u hu v hv
    have err:=the_distance_between_two_spatial_samples_is_at_most_their_orthogonal_projected_chord_plus_their_absolute_height_difference un (F u) (F v)
    change dist (F u) (F v)≤dist (P (F u)) (P (F v))+|H (F u)-H (F v)| at err
    rw [chordEq u (sub hu) v (sub hv)] at err
    have h:=(limits.2 v (closedBall_subset_closedBall dr hv) u (closedBall_subset_closedBall dr hu)).trans (mul_le_mul_of_nonneg_right near dist_nonneg)
    change m/2*dist u v≤dist (P (F u)) (P (F v))
    linarith only [err,h,chord u hu v hv]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.CenteredOriginalLimitDisk.near_either_face_of_a_strict_slab_its_own_original_projected_material_sections_remain_entirely_inside_the_prescribed_thin_open_band
