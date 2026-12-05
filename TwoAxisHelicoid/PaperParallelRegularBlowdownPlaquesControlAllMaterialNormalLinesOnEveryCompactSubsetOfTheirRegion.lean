import TwoAxisHelicoid.PaperAnOriginalPlanarBlowdownForcesUniformHorizontalMaterialAndNormalControlThroughoutEveryFixedPuncturedShell
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace

/-- Uniform unoriented normal control uses only the directions of the regular plaques over
the compact set. The heights of the plaques can be arbitrary. -/
theorem uniform_material_normal_lines_over_any_compact_set_of_parallel_regular_blowdown_plaques
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    {a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (reg:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V→
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {n:E3}{K:Set E3}(ck:IsCompact K)
    (plaques:∀z∈K,z∈L→∃hz:z∈L\S,
      n=euclideanUnitChartNormal (A.patches z hz).position 0 ∨
      n= -euclideanUnitChartNormal (A.patches z hz).position 0)
    {ε:ℝ}(ep:0<ε):
    let X:=coordinateToEuclidean ∘ s.position
    ∀ᶠ i in (l:Filter ℕ),∀q:s.carrier,a i • X q∈K→
      ‖N (X q)-n‖<ε ∨ ‖N (X q)+n‖<ε:=by
  intro X
  let Y:=fun i (q:s.carrier)=>a i • X q
  let prop:=fun (_:ℕ) (q:s.carrier)=>‖N (X q)-n‖<ε ∨ ‖N (X q)+n‖<ε
  let _ : Nonempty s.carrier:=s.topologicalType.surjective.nonempty
  obtain ⟨_,unit,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  have seq(z:E3)(zk:z∈K)(q:ℕ→s.carrier)(lim:Tendsto (fun i=>Y i (q i)) (l:Filter ℕ) (𝓝 z)):
      ∀ᶠ i in (l:Filter ℕ),prop i (q i):=by
    have zl:z∈L:=by
      by_contra miss
      obtain ⟨V,nb,ev⟩:=outside z miss
      have inV:∀ᶠ i in (l:Filter ℕ),Y i (q i)∈V:=lim nb
      obtain ⟨i,inside,none⟩:=(inV.and (ev.filter_mono finer)).exists
      exact none (q i) inside
    obtain ⟨hz,sign⟩:=plaques z zk zl
    obtain ⟨σ,sg,nlim⟩:=regular_seq_unit_normal_tendsto unit orth A finer reg hits outside hz lim
    let m:=euclideanUnitChartNormal (A.patches z hz).position 0
    change n=m ∨ n= -m at sign
    change Tendsto (fun i=>N (X (q i))) (l:Filter ℕ) (𝓝 (σ • m)) at nlim
    have orient:σ • m=n ∨ σ • m= -n:=by
      rcases sg with h|h <;> rcases sign with e|e <;> simp [h,e]
    rcases orient with h|h
    · rw [h] at nlim
      exact (Metric.tendsto_nhds.mp nlim ε ep).mono fun i hi=>Or.inl (by simpa [dist_eq_norm] using hi)
    · rw [h] at nlim
      exact (Metric.tendsto_nhds.mp nlim ε ep).mono fun i hi=>Or.inr (by simpa [dist_eq_norm] using hi)
  obtain ⟨b,bp,ev⟩:=uniform_neighborhood_of_converging_seeds l finer Y prop ck seq
  exact ev.mono fun i good q hq=>good (Y i q) hq q (by simpa using bp)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.uniform_material_normal_lines_over_any_compact_set_of_parallel_regular_blowdown_plaques
