import TwoAxisHelicoid.PaperAxialSingularConfinementFromRegularCentralPlane
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology Manifold ContDiff RealInnerProductSpace
/-- For the common central true axis, the closed set of singular heights
equals exactly the set of full flat levels. There is one singular point
on each such level and no singular points elsewhere. -/
theorem raw_true_axis_singular_heights_iff_full_flat_levels
    (s:PaperSurface) (horizontal:∀ t:ℝ, (![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀ t:ℝ, (![0,0,t]:Fin 3→ℝ)∈range s.position)
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    (shrinks:Tendsto a atTop (𝓝 0)) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular:∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ x∈L,∀ V∈𝓝 x,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ x∉L,∃ V∈𝓝 x,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    {m:E3}(axis:m=e1 ∨ m=e3)(flat:IsFlatBlowdownPlane A m 0)
    (conf:∀z∈S,z=inner ℝ z m • m ∧ IsFlatBlowdownPlane A m (inner ℝ z m)):
    let J:Set ℝ:={t|t • m∈S}
    IsClosed J ∧ 0∈J ∧ S=(fun t:ℝ=>t • m) '' J ∧ ∀t:ℝ,t∈J ↔ IsFlatBlowdownPlane A m t:=by
  intro J
  have org:=paper_two_axis_blowdown_singular_origin s horizontal vertical a A.positive shrinks regular
  have eh(t:ℝ):inner ℝ (t • m) m=t:=by rw [real_inner_smul_left,real_inner_self_eq_norm_sq,flat.1];ring
  refine ⟨A.closedS.preimage (continuous_id.smul continuous_const),by simpa [J] using org,?_,?_⟩
  · ext z
    constructor
    · intro sz
      have eq:=(conf z sz).1
      exact ⟨inner ℝ z m,show inner ℝ z m • m∈S from eq ▸ sz,eq.symm⟩
    · rintro ⟨t,ht,rfl⟩;exact ht
  intro t
  constructor
  · intro ht
    simpa only [eh] using (conf (t • m) ht).2
  · intro ht
    by_cases nz:t=0
    · subst t;simpa [J] using org
    change t • m ∈ S
    rcases axis with rfl|rfl
    · have eq:=x1_plane_unique_singular_point paper_unconditional_one_sided_disk_estimate
        paper_unconditional_two_near_sheets_estimate s horizontal vertical a shrinks finer A blowup regular hits outside nz ht
      have core:coordinateToEuclidean ![t,0,0]∈S∩{z:E3|z 0=t}:=eq ▸ mem_singleton _
      have id:t • e1=coordinateToEuclidean ![t,0,0]:=by apply PiLp.ext;intro i;fin_cases i <;> simp [e1,coordinateToEuclidean]
      exact id ▸ core.1
    · have eq:=horizontal_plane_unique_singular_point paper_unconditional_one_sided_disk_estimate
        paper_unconditional_two_near_sheets_estimate s horizontal vertical a shrinks finer A blowup regular hits outside nz ht
      have core:coordinateToEuclidean ![0,0,t]∈S∩{z:E3|z 2=t}:=eq ▸ mem_singleton _
      have id:t • e3=coordinateToEuclidean ![0,0,t]:=by apply PiLp.ext;intro i;fin_cases i <;> simp [e3,coordinateToEuclidean]
      exact id ▸ core.1
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_true_axis_singular_heights_iff_full_flat_levels
