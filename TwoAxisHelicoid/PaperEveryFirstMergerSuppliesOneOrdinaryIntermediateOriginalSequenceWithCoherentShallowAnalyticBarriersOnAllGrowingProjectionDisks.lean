import TwoAxisHelicoid.PaperTheSameActualSignedIntermediateMagnificationOfEachFirstMergerSuppliesOneShallowAnalyticMaterialBarrierAcrossEveryFixedProjectionDisk
import TwoAxisHelicoid.PaperTheRadiusTimesCurvatureOfEveryUnmarkedEmbeddedMinimalPuncturedTorusIsUnboundedAtInfinityAndSomeRawBlowdownHasAUnitSphereSingularity
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace
/-- A single ordinary sequence of the original dilations captures simultaneously
the true normal-axis contact, scale separation, and every compact part of the signed
unit-height plane. Every further selection preserves this material convergence. -/
theorem FirstMergerRawBlowdown.an_ordinary_intermediate_sequence_has_coherent_shallow_analytic_material_barriers_on_all_disks
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a){m:E3}
    (flat:IsFlatBlowdownPlane D.atlas m 0):
    let X:=coordinateToEuclidean ∘ s.position
    ∃(j:ℕ→ℕ)(b:ℕ→ℝ)(σ:ℝ)(ψ:ℕ→ℂ→s.carrier),Tendsto j atTop atTop ∧ (∀i,0<b i) ∧ (σ=1 ∨ σ= -1) ∧
      Tendsto b atTop (𝓝 0) ∧ Tendsto (fun i=>a (j i)/b i) atTop (𝓝 0) ∧
      (∀i,b i • X (ψ i 0)=σ • m) ∧
      ∀K>0,∀ε>0,∀ᶠ i in atTop,
        let g:=fun z=>inner ℝ m (b i • X (ψ i z))
        ContinuousOn (ψ i) (ball 0 K) ∧ (∀z∈ball (0:ℂ) K,AnalyticAt ℝ g z) ∧
        (∀z∈ball (0:ℂ) K,|g z-σ|<ε ∧ b i • X (ψ i z)=concentrationPlaneInclusion flat.1 z+g z • m) ∧
        ∀z∈ball (0:ℂ) K,∀w∈ball (0:ℂ) K,|g z-g w|≤ε*dist z w:=by
  intro X
  obtain ⟨b,σ,ψ,bp,sg,bz,ratio,anchor,rows⟩:=D.the_same_signed_intermediate_original_scale_has_analytic_shallow_barriers_on_every_fixed_disk flat
  let u:=fun k:ℕ=>1/((k:ℝ)+1)
  have pos(k:ℕ):0<u k:=by dsimp [u];positivity
  have lim:Tendsto u atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  have selectRow(k:ℕ):∃i:ℕ,k ≤ i ∧ b i<u k ∧ a i/b i<u k ∧ b i • X (ψ i 0)=σ • m ∧
      let g:=fun z=>inner ℝ m (b i • X (ψ i z))
      let U:=ball (0:ℂ) ((k:ℝ)+1)
      ContinuousOn (ψ i) U ∧ (∀z∈U,AnalyticAt ℝ g z) ∧
      (∀z∈U,|g z-σ|<u k ∧ b i • X (ψ i z)=concentrationPlaneInclusion flat.1 z+g z • m) ∧
      ∀z∈U,∀w∈U,|g z-g w|≤u k*dist z w:=by
    have large:∀ᶠ i in (D.l:Filter ℕ),k ≤ i:=D.finer (eventually_ge_atTop k)
    exact (large.and ((bz.eventually_lt_const (pos k)).and ((ratio.eventually_lt_const (pos k)).and (anchor.and (rows _ (by positivity) _ (pos k)))))).exists
  choose j jge sb sr sa sc using selectRow
  refine ⟨j,b ∘ j,σ,fun k=>ψ (j k),tendsto_atTop_mono jge tendsto_id,fun i=>bp _,sg,
    squeeze_zero (fun i=>(bp _).le) (fun i=>(sb i).le) lim,
    squeeze_zero (fun i=>(div_pos (D.marks.positive _) (bp _)).le) (fun i=>(sr i).le) lim,sa,?_⟩
  intro K _ ε ep
  obtain ⟨k,hk⟩:=exists_nat_gt K
  filter_upwards [eventually_ge_atTop k,lim.eventually_lt_const ep] with i big sm
  have le:(k:ℝ) ≤ i:=by exact_mod_cast big
  have sub:ball (0:ℂ) K⊆ball 0 ((i:ℝ)+1):=ball_subset_ball (by linarith)
  exact ⟨(sc i).1.mono sub,fun z hz=>(sc i).2.1 z (sub hz),(fun z hz=>⟨((sc i).2.2.1 z (sub hz)).1.trans sm,((sc i).2.2.1 z (sub hz)).2⟩),fun z hz w hw=>((sc i).2.2.2 z (sub hz) w (sub hw)).trans (mul_le_mul_of_nonneg_right sm.le dist_nonneg)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.FirstMergerRawBlowdown.an_ordinary_intermediate_sequence_has_coherent_shallow_analytic_material_barriers_on_all_disks
