import TwoAxisHelicoid.PaperSingleSheetUniformNormalSeparation
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology InnerProductSpace
open scoped Topology Manifold ContDiff RealInnerProductSpace
noncomputable section

/-- A sequential property along one blowdown ultrafilter holds uniformly
in a fixed neighborhood if it holds for every choice of approaching
surface points on that same ultrafilter. -/
theorem uniform_physical_neighborhood_of_all_selected_points {X M:Type*} [MetricSpace X]
    {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) (Y:ℕ→M→X) (H:ℕ→M→Prop) {x:X}
    (test:∀ p:ℕ→M,Tendsto (fun j=>Y j (p j)) (l:Filter ℕ) (𝓝 x) → ∀ᶠ j in (l:Filter ℕ),H j (p j)) :
    ∃ r:ℝ,0<r ∧ ∀ᶠ j in (l:Filter ℕ),∀ p:M,dist (Y j p) x<r → H j p := by
  classical
  by_contra missing
  let e (k:ℕ):ℝ:=1/((k:ℝ)+1)
  have ep (k:ℕ):0<e k:=by dsimp [e];positivity
  have el:Tendsto e atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  let D (k j:ℕ):=∃ p:M,dist (Y j p) x<e k ∧ ¬H j p
  have ev (k:ℕ):∀ᶠ j in (l:Filter ℕ),D k j:=by
    apply Ultrafilter.frequently_iff_eventually.mp
    intro noHit
    apply missing
    refine ⟨e k,ep k,noHit.mono ?_⟩
    intro j empty p near
    by_contra bad
    exact empty ⟨p,near,bad⟩
  let k:=fun j=>Nat.findGreatest (fun i=>D i j) j
  have far:Tendsto k (l:Filter ℕ) atTop:=by
    apply Filter.tendsto_atTop.mpr
    intro m
    filter_upwards [finer (eventually_ge_atTop m),ev m] with j ge hit
    exact Nat.le_findGreatest ge hit
  have good:∀ᶠ j in (l:Filter ℕ),D (k j) j:=(ev 0).mono fun j h=>Nat.findGreatest_spec (P:=fun i=>D i j) (Nat.zero_le j) h
  obtain ⟨_,p₀,_,_⟩:=(ev 0).exists
  have chooseData (j:ℕ):∃ p:M,D (k j) j→dist (Y j p) x<e (k j) ∧ ¬H j p:=by
    by_cases d:D (k j) j
    · obtain ⟨p,h⟩:=d;exact ⟨p,fun _=>h⟩
    · exact ⟨p₀,fun h=>False.elim (d h)⟩
  choose p h using chooseData
  have data:=good.mono fun j d=>h j d
  have conv:Tendsto (fun j=>Y j (p j)) (l:Filter ℕ) (𝓝 x):=tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero' (.of_forall fun _=>dist_nonneg) (data.mono fun _ d=>d.1.le) (el.comp far))
  obtain ⟨_,yes,no⟩:=((test p conv).and (data.mono fun _ h=>h.2)).exists
  exact no yes

/-- All genuine normals in a small fixed ambient neighborhood of a regular
limit point are eventually close to its unoriented normal, simultaneously. -/
theorem raw_uniform_nearby_unoriented_normals
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) {S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L) {x:E3} (hx:x∈L \ S)
    (regular:∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ y∈L,∀ V∈𝓝 y,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ y∉L,∃ V∈𝓝 y,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    (N:s.carrier→E3) (unit:∀ q,‖N q‖=1)
    (orth:∀ q v,⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v),N q⟫_ℝ=0)
    {ε:ℝ} (ep:0<ε) :
    let n:=euclideanUnitChartNormal (A.patches x hx).position 0
    ∃ r:ℝ,0<r ∧ ∀ᶠ j in (l:Filter ℕ),∀ p:s.carrier,dist (a j • coordinateToEuclidean (s.position p)) x<r →
      ‖N p-n‖<ε ∨ ‖N p+n‖<ε := by
  intro n
  apply uniform_physical_neighborhood_of_all_selected_points finer
  intro p conv
  obtain ⟨σ,sign,h⟩:=regular_seq_unit_normal_tendsto unit orth A finer regular hits outside hx conv
  have tail:=Metric.tendsto_nhds.mp h ε ep
  rcases sign with rfl|rfl
  · exact tail.mono fun j near=>Or.inl (by simpa only [one_smul,dist_eq_norm] using near)
  · exact tail.mono fun j near=>Or.inr (by simpa only [neg_one_smul,dist_eq_norm,sub_neg_eq_add] using near)
end
end TwoAxisHelicoid.Paper
