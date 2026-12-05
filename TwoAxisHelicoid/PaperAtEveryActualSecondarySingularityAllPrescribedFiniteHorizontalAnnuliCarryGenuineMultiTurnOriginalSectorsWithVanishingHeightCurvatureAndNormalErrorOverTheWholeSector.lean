import TwoAxisHelicoid.PaperEachTrueSecondarySingularityHasOneSequenceOfMaterialCentersBearingOriginalAlignedMacroscopicSpiralsOfEverySlopeWithVanishingRelativeInnerRadiusAndDivergingRelativeOuterRadius
import TwoAxisHelicoid.PaperAlignedTrueOriginalSpiralSectorsInAnySecondaryFrameHaveExplicitUniformNormalizedHeightCurvatureAndUnorientedNormalBoundsOnEveryFixedPolarAnnulus
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold
/-- The full physical support plane through a moving secondary concentration
carries genuine many-turn sectors. At every mark in a prescribed annulus
the heights, rescaled curvatures and unoriented normal errors are small. -/
theorem every_secondary_curvature_concentration_carries_whole_finite_multiturn_material_annuli_with_arbitrarily_small_normalized_height_curvature_and_normal_error
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {w n:E3}(nz:w≠0)(wh:inner ℝ w n=0)(flat:IsFlatBlowdownPlane D.atlas n 0)
    {ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    {t:ℕ→ℝ}{o:ℕ→E3}(tp:∀ᶠ i in (D.l:Filter ℕ),0<t i)(tz:Tendsto t (D.l:Filter ℕ) (𝓝 0))(ow:Tendsto o (D.l:Filter ℕ) (𝓝 w))
    {x:E3}(xs:x∈ActualSecondaryCurvatureConcentrations s a t o (D.l:Filter ℕ)):
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    let Z:=fun i (q:s.carrier)=>(t i)⁻¹ • (X i q-o i)
    ∃v:ℕ→s.carrier,Tendsto (fun i=>Z i (v i)) (D.l:Filter ℕ) (𝓝 x) ∧
      ∀ m : ℕ, 24 ≤ m → ∀ r R ε : ℝ, 0 < r → r < R → 0 < ε →
      ∃σ L:ℝ,∃ρ:ℕ→ℝ,0<σ ∧ 0<L ∧
      ∀ᶠ i in (D.l:Filter ℕ),ρ i<t i*r ∧ t i*R<L ∧
        ∃G:OriginalAnchoredBlowupGraph (X i) (fun q=>a i • s.position q) (v i) (ρ i) L m σ 0,
        ∀u∈almostFlatLogRegion (ρ i/4) L G.α m,t i*r≤Real.exp u.re → Real.exp u.re≤t i*R →
          let q:=G.Ψ u
          let nx:=ν (coordinateToEuclidean (s.position q))
          |inner ℝ (Z i q-x) n|<ε ∧ t i*surfaceCurvatureScale (fun q=>a i • s.position q) q<ε ∧
            (‖nx-n‖<ε ∨ ‖nx+n‖<ε) := by
  intro X Z
  obtain ⟨v,vw,all⟩:=every_true_secondary_singularity_has_same_filter_original_cores_with_aligned_macroscopic_graphs_of_all_slopes_and_arbitrarily_many_turns_on_all_secondary_scales D nz wh flat normal tp tz ow xs
  change Tendsto (fun i=>Z i (v i)) (D.l:Filter ℕ) (𝓝 x) at vw
  refine ⟨v,vw,?_⟩
  intro m count r R ε rp rR ep
  have Rp:=rp.trans rR
  let F:=4+2*Real.pi*(m:ℝ)
  have Fn:0≤F:=by dsimp only [F];positivity
  let η:=min (ε*r/2) (min (ε/(4*(1+F))) (ε/(4*((1+F)*R))))
  have ηp:0<η:=lt_min (by positivity) (lt_min (by positivity) (by positivity))
  obtain ⟨σ,L,ρ,sp,sm,lp,ρp,ratio,graphs⟩:=all m count η ηp
  have sc:σ/r<ε:=(div_lt_iff₀ rp).mpr ((sm.trans (min_le_left _ _)).trans_lt (half_lt_self (mul_pos ep rp)))
  have sn:2*(σ+σ*F)<ε:=by
    have b:σ≤ε/(4*(1+F)):=sm.trans ((min_le_right _ _).trans (min_le_left _ _))
    nlinarith only [(le_div_iff₀ (by positivity:0<4*(1+F))).mp b,ep]
  have sh:(σ*F+σ)*R≤ε/4:=by
    have b:σ≤ε/(4*((1+F)*R)):=sm.trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith only [(le_div_iff₀ (by positivity:0<4*((1+F)*R))).mp b,show σ*(4*((1+F)*R))=4*((σ*F+σ)*R) by ring]
  let K:=3+σ*(2*Real.pi*(m:ℝ))
  have kp:0<K:=by dsimp only [K];positivity
  have outer:Tendsto (fun i=>t i*R) (D.l:Filter ℕ) (𝓝 0):=by simpa only [zero_mul] using tz.mul_const R
  have h0:Tendsto (fun i=>K*(ρ i/t i)) (D.l:Filter ℕ) (𝓝 0):=by simpa only [mul_zero] using ratio.const_mul K
  refine ⟨σ,L,ρ,sp,lp,?_⟩
  filter_upwards [tp,graphs,ratio.eventually_lt_const rp,outer.eventually_lt_const lp,h0.eventually_lt_const (show 0<ε/4 by positivity),Metric.tendsto_nhds.mp vw (ε/4) (by positivity)] with i pos ⟨G,align,_⟩ small out thin loc
  have lower:ρ i<t i*r:=by rw [mul_comm];exact (div_lt_iff₀ pos).mp small
  have wd:ρ i<L:=lower.trans ((mul_lt_mul_of_pos_left rR pos).trans out)
  refine ⟨lower,out,G,?_⟩
  intro u um lo hi q nx
  have data:=each_original_anchored_material_spiral_in_its_actual_secondary_zoom_has_quantitative_true_height_curvature_and_normal_bounds_on_every_testing_annulus normal (D.marks.positive i) pos (o i) flat.1 G (ρp i) wd sp.le (mul_nonneg sp.le Fn) align rp lower.le um lo hi
  have ht:|inner ℝ (Z i q-Z i (v i)) n|≤K*(ρ i/t i)+(σ*F+σ)*R:=data.1
  refine ⟨?_,data.2.1.trans_lt sc,data.2.2.imp (fun h=>h.trans_lt sn) (fun h=>h.trans_lt sn)⟩
  have center:=abs_real_inner_le_norm (Z i (v i)-x) n
  rw [flat.1,mul_one,←dist_eq_norm] at center
  rw [show Z i q-x=(Z i q-Z i (v i))+(Z i (v i)-x) by abel,inner_add_left]
  exact (abs_add_le _ _).trans_lt (by linarith only [ht,sh,thin,center,loc,ep])
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_secondary_curvature_concentration_carries_whole_finite_multiturn_material_annuli_with_arbitrarily_small_normalized_height_curvature_and_normal_error
