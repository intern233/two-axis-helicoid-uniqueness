import TwoAxisHelicoid.PaperRawSupportContactArcBarrier
import TwoAxisHelicoid.PaperRadialArcUniformLimit
import TwoAxisHelicoid.PaperFirstSupportContactArc

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Topology Metric Manifold InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace unitInterval NNReal

/-- Bounded radial-length curves on the actual approximating surfaces'
positive-side complement have a limit along the original filter, and
that entire limiting curve stays strictly inside the halfspace. This
is stronger than merely ruling out the origin as an endpoint. -/
theorem BlowdownRegularAtlas.positive_radial_arcs_stay_above_a_regular_punctured_plane
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) {S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L) {x:E3} (reg:x∈L \ S)
    (regular:∀ y∉S,∃ V∈𝓝 y,∃ B:ℝ,∀ᶠ j in atTop,∀ q:s.carrier,a j • coordinateToEuclidean (s.position q)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) q≤B)
    (hits:∀ y∈L,∀ V∈𝓝 y,∀ᶠ j in atTop,∃ q:s.carrier,a j • coordinateToEuclidean (s.position q)∈V)
    (outside:∀ y∉L,∃ V∈𝓝 y,∀ᶠ j in atTop,∀ q:s.carrier,a j • coordinateToEuclidean (s.position q)∉V)
    (N:s.carrier→E3) (nc:Continuous N) (un:∀ q,‖N q‖=1)
    (orth:∀ q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    (P:E3→L[ℝ]ℂ) (T:E3→L[ℝ]ℝ) (split:∀ v:E3,‖v‖≤‖P v‖+|T v|)
    (central:∀y∈S,T y=0→y=0)
    (side:∀ y∈A.leaf x,0<T y ∧ ¬HasDoubleNormalSheets s N a l S L y)
    (full:∀ y,T y=0 → y≠0 → y∈closure (A.leaf x))
    (γ:ℕ→C(unitInterval,E3)) {C:Set E3} (cc:IsCompact C) (inside:C⊆{y|0<T y}) (start:∀ j,γ j 0∈C)
    (pos:∀ j t,0<T (γ j t)) (avoid:∀ᶠ j in (l:Filter ℕ),∀ t,γ j t∉range (fun q:s.carrier=>a j • coordinateToEuclidean (s.position q)))
    {B:ℝ≥0} (lr:∀ j,LipschitzWith B (fun t=>Real.log ‖γ j t‖))
    (ld:∀ j,LipschitzWith B (fun t=>(1/2:ℝ) • (‖γ j t‖⁻¹ • γ j t))) :
    ∃ f:C(unitInterval,E3),TendstoUniformly (fun j t=>γ j t) f (l:Filter ℕ) ∧ ∀ t,0<T (f t) := by
  have nz(y:E3)(h:0<T y):y≠0:=by intro eq;rw [eq,map_zero] at h;exact (lt_irrefl _ h)
  obtain ⟨f,conv,nonzero⟩:=radial_lipschitz_arcs_have_nonvanishing_uniform_ultralimit l _ cc
    ⟨_,start 0⟩ (fun y hy=>nz _ (inside hy)) start (fun j t=>nz _ (pos j t)) lr ld
  have h0:0<T (f 0):=inside (cc.isClosed.mem_of_tendsto (conv.tendsto_at 0) (Eventually.of_forall start))
  have nonneg(t:unitInterval):0≤T (f t):=ge_of_tendsto' (T.continuous.continuousAt.tendsto.comp (conv.tendsto_at t)) (fun j=>(pos j t).le)
  refine ⟨f,conv,?_⟩
  intro t
  by_contra bad
  have z:T (f t)=0:=le_antisymm (not_lt.mp bad) (nonneg t)
  let initial:C(unitInterval,unitInterval):=⟨fun s=>t*s,continuous_const.mul continuous_id⟩
  let h:C(unitInterval,ℝ):=(⟨T,T.continuous⟩:C(E3,ℝ)).comp (f.comp initial)
  have i0:initial 0=0:=mul_zero _
  have i1:initial 1=t:=mul_one _
  obtain ⟨τ,hz,hp⟩:=reparametrize_first_zero_of_nonnegative_path h
    (by change 0<T (f (initial 0));rwa [i0]) (fun t=>nonneg _) (by change T (f (initial 1))=0;rwa [i1])
  let ρ:=initial.comp τ
  have noS:f (ρ 0)∉S:=fun hs=>nonzero _ (central _ hs hz)
  have cross:=A.raw_single_leaf_blocks_uniform_arcs_from_regular_support finer reg regular hits outside N nc un orth P T split side
    (f.comp ρ) (fun j=>(γ j).comp ρ) (conv.comp ρ) noS hz (full _ hz (nonzero _)) hp
  obtain ⟨j,⟨t,meet⟩,free⟩:=(cross.and avoid).exists
  exact free _ meet
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.positive_radial_arcs_stay_above_a_regular_punctured_plane

