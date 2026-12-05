import TwoAxisHelicoid.PaperAtAnIntermediateOriginalScaleEveryFirstMergerExhibitsAnEntireTranslatedPlaneThroughATrueMaterialPointAtUnitNormalHeight
import TwoAxisHelicoid.PaperTheRadiusTimesCurvatureOfEveryUnmarkedEmbeddedMinimalPuncturedTorusIsUnboundedAtInfinityAndSomeRawBlowdownHasAUnitSphereSingularity
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace
/-- A single ordinary sequence of the original dilations captures simultaneously
the true normal-axis contact, scale separation, and every compact part of the signed
unit-height plane. Every further selection preserves this material convergence. -/
theorem FirstMergerRawBlowdown.an_ordinary_intermediate_sequence_samples_the_whole_unit_offset_plane
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a){m:E3}
    (flat:IsFlatBlowdownPlane D.atlas m 0):
    let X:=coordinateToEuclidean ∘ s.position
    ∃(j:ℕ→ℕ)(b:ℕ→ℝ)(σ:ℝ)(ψ:ℕ→ℂ→s.carrier),Tendsto j atTop atTop ∧ (∀i,0<b i) ∧ (σ=1 ∨ σ= -1) ∧
      Tendsto b atTop (𝓝 0) ∧ Tendsto (fun i=>a (j i)/b i) atTop (𝓝 0) ∧
      (∀i,b i • X (ψ i 0)=σ • m) ∧
      ∀K>0,∀ε>0,∀ᶠ i in atTop,∀z∈closedBall (0:ℂ) K,
        dist (b i • X (ψ i z)) (concentrationPlaneInclusion flat.1 z+σ • m)<ε:=by
  intro X
  obtain ⟨b,σ,ψ,bp,sg,bz,ratio,anchor,rows⟩:=D.an_intermediate_genuine_scale_samples_the_entire_parallel_plane_at_signed_unit_height flat
  let u:=fun k:ℕ=>1/((k:ℝ)+1)
  have pos(k:ℕ):0<u k:=by dsimp [u];positivity
  have lim:Tendsto u atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  have selectRow(k:ℕ):∃i:ℕ,k ≤ i ∧ b i<u k ∧ a i/b i<u k ∧ b i • X (ψ i 0)=σ • m ∧
      ∀z∈closedBall (0:ℂ) ((k:ℝ)+1),dist (b i • X (ψ i z)) (concentrationPlaneInclusion flat.1 z+σ • m)<u k:=by
    have large:∀ᶠ i in (D.l:Filter ℕ),k ≤ i:=D.finer (eventually_ge_atTop k)
    exact (large.and ((bz.eventually_lt_const (pos k)).and ((ratio.eventually_lt_const (pos k)).and (anchor.and (rows _ (by positivity) _ (pos k)))))).exists
  choose j jge sb sr sa sc using selectRow
  refine ⟨j,b ∘ j,σ,fun k=>ψ (j k),tendsto_atTop_mono jge tendsto_id,fun i=>bp _,sg,
    squeeze_zero (fun i=>(bp _).le) (fun i=>(sb i).le) lim,
    squeeze_zero (fun i=>(div_pos (D.marks.positive _) (bp _)).le) (fun i=>(sr i).le) lim,sa,?_⟩
  intro K _ ε ep
  obtain ⟨k,hk⟩:=exists_nat_gt K
  filter_upwards [eventually_ge_atTop k,lim.eventually_lt_const ep] with i big sm
  intro z hz
  apply (sc i z _).trans sm
  apply closedBall_subset_closedBall _ hz
  have le:(k:ℝ) ≤ i:=by exact_mod_cast big
  linarith
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.FirstMergerRawBlowdown.an_ordinary_intermediate_sequence_samples_the_whole_unit_offset_plane
