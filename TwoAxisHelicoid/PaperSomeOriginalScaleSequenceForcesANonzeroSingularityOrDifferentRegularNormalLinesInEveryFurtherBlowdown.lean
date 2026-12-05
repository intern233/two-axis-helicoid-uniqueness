import TwoAxisHelicoid.PaperArbitrarilyFarOriginalAnnuliOfFixedRadiusRatioEscapeEveryUnorientedNormalLineEvenWithMovingAxes
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- One positive shrinking sequence works for every candidate plane normal and
for every genuine blowdown subsequently extracted from it. In the same fixed
compact annulus some support point is singular or its regular tangent normal
line stays a definite distance from the proposed line. -/
theorem some_original_scale_sequence_forces_a_nonzero_singularity_or_a_uniformly_different_regular_normal_for_every_axis
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N):
    ∃a:ℕ→ℝ,(∀i,0<a i) ∧ Tendsto a atTop (𝓝 0) ∧
    ∀(f:ℕ→ℕ),StrictMono f → ∀{l:Ultrafilter ℕ},(l:Filter ℕ)≤atTop →
    ∀{S L:Set E3}(A:BlowdownRegularAtlas s (a ∘ f) l S L),
    (∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a (f i) • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a (f i) • s.position q) p≤B) →
    (∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a (f i) • coordinateToEuclidean (s.position p)∈V) →
    (∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a (f i) • coordinateToEuclidean (s.position p)∉V) →
    ∀v:E3,‖v‖=1 → ∃x∈L,Real.exp (-1)≤‖x‖ ∧ ‖x‖≤Real.exp 1 ∧
      (x∈S ∨ ∃hx:x∈L\S,
        let n:=euclideanUnitChartNormal (A.patches x hx).position 0
        1/8≤dist n v ∧ 1/8≤dist n (-v)):=by
  classical
  let X:=coordinateToEuclidean ∘ s.position
  obtain ⟨_,nu,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  choose j far escapes using arbitrarily_large_original_annuli_escape_every_unoriented_normal_axis s normal
  let a(i:ℕ):=Real.exp (-(j i:ℝ))
  have ap(i):0<a i:=Real.exp_pos _
  have jlarge:Tendsto (fun i=>(j i:ℝ)) atTop atTop:=tendsto_atTop_mono (fun i=>show (i:ℝ)≤j i by exact_mod_cast far i) tendsto_natCast_atTop_atTop
  have sh:Tendsto a atTop (𝓝 0):=Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp jlarge)
  refine ⟨a,ap,sh,?_⟩
  intro f inc l finer S L A regular hits outside v vu
  choose p radial pos neg using fun i:ℕ=>escapes (f i) v vu
  let Y(i:ℕ):=a (f i) • X (p i)
  have radius(i:ℕ):Real.exp (-1)<a (f i)+‖Y i‖ ∧ a (f i)+‖Y i‖<Real.exp 1:=by
    have eq:a (f i)+‖Y i‖=Real.exp (Real.log (1+‖X (p i)‖)-(j (f i):ℝ)):=by
      rw [show Y i=a (f i) • X (p i) from rfl,norm_smul,Real.norm_of_nonneg (ap _).le,sub_eq_add_neg,Real.exp_add,
        Real.exp_log (by positivity)]
      dsimp only [a];ring
    rw [eq]
    exact ⟨Real.exp_lt_exp.mpr (abs_lt.mp (radial i)).1,Real.exp_lt_exp.mpr (abs_lt.mp (radial i)).2⟩
  have bounded:∀ᶠ i in (l:Filter ℕ),Y i∈closedBall (0:E3) (Real.exp 1):=.of_forall fun i=>mem_closedBall_zero_iff.mpr (by linarith [(radius i).2,ap (f i)])
  obtain ⟨x,inside,lim⟩:=(isCompact_closedBall (0:E3) (Real.exp 1)).ultrafilter_le_nhds' (l.map Y) bounded
  have cv:Tendsto Y (l:Filter ℕ) (𝓝 x):=lim
  have xl:x∈L:=by
    by_contra off
    obtain ⟨V,hV,no⟩:=outside x off
    have inV:∀ᶠ i in (l:Filter ℕ),Y i∈V:=cv hV
    obtain ⟨i,hp,miss⟩:=(inV.and (no.filter_mono finer)).exists
    exact miss (p i) hp
  have sz:Tendsto (fun i=>a (f i)+‖Y i‖) (l:Filter ℕ) (𝓝 (0+‖x‖)):=((sh.comp inc.tendsto_atTop).mono_left finer).add cv.norm
  have low:Real.exp (-1)≤‖x‖:=by simpa using ge_of_tendsto sz (.of_forall fun i=>(radius i).1.le)
  refine ⟨x,xl,low,mem_closedBall_zero_iff.mp inside,?_⟩
  by_cases singular:x∈S
  · exact Or.inl singular
  let hx:x∈L\S:=⟨xl,singular⟩
  obtain ⟨σ,sg,approx⟩:=regular_seq_unit_normal_tendsto nu orth A finer regular hits outside hx (p:=p) cv
  let m:=euclideanUnitChartNormal (A.patches x hx).position 0
  change Tendsto (fun i=>N (X (p i))) (l:Filter ℕ) (𝓝 (σ • m)) at approx
  have plus:1/8≤dist (σ • m) v:=ge_of_tendsto (approx.dist tendsto_const_nhds) (.of_forall pos)
  have minus:1/8≤dist (σ • m) (-v):=ge_of_tendsto (approx.dist tendsto_const_nhds) (.of_forall neg)
  refine Or.inr ⟨hx,?_⟩
  change 1/8≤dist m v ∧ 1/8≤dist m (-v)
  rcases sg with h|h
  · simpa only [h,one_smul] using And.intro plus minus
  · rw [h,neg_one_smul] at plus minus
    exact ⟨by simpa only [dist_neg_neg] using minus,by rw [←dist_neg_neg m (-v),neg_neg];exact plus⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.some_original_scale_sequence_forces_a_nonzero_singularity_or_a_uniformly_different_regular_normal_for_every_axis
