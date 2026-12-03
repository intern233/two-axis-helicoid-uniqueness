import TwoAxisHelicoid.TwoAxisLeafDoubleSheet
import Mathlib.Data.Nat.Find
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology InnerProductSpace
open scoped Topology Manifold ContDiff RealInnerProductSpace
noncomputable section

/-- Failure of double-sheet convergence is equivalent to a fixed physical
radius on which all true approximating centers eventually have no second
normal intersection. The same indices are used for the centers, normal
directions, distances and the second surface points. -/
theorem no_double_normal_sheets_iff_uniform_physical_normal_separation
    (s:PaperSurface) (N:s.carrier→E3) (a:ℕ→ℝ) (l:Ultrafilter ℕ) (finer:(l:Filter ℕ)≤atTop)
    {S L:Set E3} {x:E3} (reg:x∈L \ S) :
    ¬HasDoubleNormalSheets s N a l S L x ↔
      ∃ r:ℝ,0<r ∧ ∀ᶠ j in (l:Filter ℕ),∀ p q:s.carrier,∀ t:ℝ,
        dist (a j • coordinateToEuclidean (s.position p)) x<r → t≠0 → |t|<r →
        a j • coordinateToEuclidean (s.position q)≠a j • coordinateToEuclidean (s.position p)+t • N p := by
  classical
  let X (j:ℕ) (p:s.carrier):=a j • coordinateToEuclidean (s.position p)
  let e (k:ℕ):ℝ:=1/((k:ℝ)+1)
  have ep (k:ℕ):0<e k:=by dsimp [e];positivity
  have el:Tendsto e atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  constructor
  · intro no
    by_contra missing
    let D (k j:ℕ):=∃ (p q:s.carrier) (t:ℝ),dist (X j p) x<e k ∧ t≠0 ∧ |t|<e k ∧ X j q=X j p+t • N p
    have ev (k:ℕ):∀ᶠ j in (l:Filter ℕ), D k j := by
      apply (Ultrafilter.frequently_iff_eventually).mp
      intro noHit
      apply missing
      refine ⟨e k,ep k,?_⟩
      filter_upwards [noHit] with j empty
      intro p q t near nz small eq
      exact empty ⟨p,q,t,near,nz,small,eq⟩
    let k:=fun j=>Nat.findGreatest (fun i=>D i j) j
    have far:Tendsto k (l:Filter ℕ) atTop:=by
      apply Filter.tendsto_atTop.mpr
      intro m
      filter_upwards [finer (eventually_ge_atTop m),ev m] with j ge hit
      exact Nat.le_findGreatest ge hit
    have good:∀ᶠ j in (l:Filter ℕ),D (k j) j:=(ev 0).mono fun j h=>Nat.findGreatest_spec (P:=fun i=>D i j) (Nat.zero_le j) h
    obtain ⟨j₀,hit₀⟩:=(ev 0).exists
    obtain ⟨z,_,_,_⟩:=hit₀
    have chooseData (j:ℕ):∃ (p q:s.carrier)(t:ℝ), D (k j) j →
        dist (X j p) x<e (k j) ∧ t≠0 ∧ |t|<e (k j) ∧ X j q=X j p+t • N p:=by
      by_cases h:D (k j) j
      · obtain ⟨p,q,t,w⟩:=h;exact ⟨p,q,t,fun _=>w⟩
      · exact ⟨z,z,0,fun h'=>False.elim (h h')⟩
    choose p q t raw using chooseData
    have data:=good.mono fun j h=>raw j h
    have decay:=el.comp far
    apply no
    refine ⟨reg,p,q,t,?_,?_,data.mono fun _ h=>⟨h.2.1,h.2.2.2⟩⟩
    · apply tendsto_iff_dist_tendsto_zero.mpr
      exact squeeze_zero' (.of_forall fun _=>dist_nonneg) (data.mono fun _ h=>h.1.le) decay
    · apply tendsto_iff_dist_tendsto_zero.mpr
      apply squeeze_zero' (.of_forall fun _=>dist_nonneg) _ decay
      exact data.mono fun j h=>by
        change dist (t j) 0≤e (k j)
        rw [Real.dist_eq,sub_zero]
        exact h.2.2.1.le
  · rintro ⟨r,rp,apart⟩ ⟨_,p,q,t,cp,ct,pair⟩
    obtain ⟨j,sep,pc,tc,extra⟩:=(apart.and ((Metric.tendsto_nhds.mp cp _ rp).and ((Metric.tendsto_nhds.mp ct _ rp).and pair))).exists
    rw [Real.dist_eq,sub_zero] at tc
    exact sep (p j) (q j) (t j) pc extra.1 tc extra.2
end
end TwoAxisHelicoid.Paper
