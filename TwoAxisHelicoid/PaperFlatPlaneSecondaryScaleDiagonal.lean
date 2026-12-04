import TwoAxisHelicoid.PaperEquatorOriginalNormalWitness

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- Given any new positive scales, select actual original surfaces at
their combined scales while retaining every prescribed first-limit
eventual requirement and a progressively finer set of positional and
normal witnesses on the whole registered countable equatorial grid. -/
theorem BlowdownRegularAtlas.select_equatorial_secondary_scale_diagonal
    {s:PaperSurface}{a:ℕ→ℝ}{l:Ultrafilter ℕ}{S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (finer:(l:Filter ℕ)≤atTop)(shrinks:Tendsto a atTop (𝓝 0))(iso:S⊆{0})
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ j in atTop,∀p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ j in atTop,∃p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ j in atTop,∀p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    (N:s.carrier→E3)(unit:∀q,‖N q‖=1)
    (orth:∀ q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    {m:E3}(flat:IsFlatBlowdownPlane A m 0)
    (ρ:ℕ→ℝ)(rp:∀i,0<ρ i)(grid:ℕ→E3)(gp:∀k,inner ℝ (grid k) m=0)(nz:∀k,grid k≠0)
    (good:ℕ→ℕ→Prop)(event:∀i,∀ᶠ j in (l:Filter ℕ),good i j):
    ∃j:ℕ→ℕ,Tendsto j atTop atTop ∧ (∀i,good i (j i)) ∧
      (∀i,0<a (j i)/ρ i) ∧ Tendsto (fun i=>a (j i)/ρ i) atTop (𝓝 0) ∧
      ∀i k:ℕ,k ≤ i→∃p:s.carrier,
        dist ((a (j i)/ρ i) • coordinateToEuclidean (s.position p)) (grid k)<1/((i:ℝ)+1) ∧
        (‖N p-m‖<1/((i:ℝ)+1) ∨ ‖N p+m‖<1/((i:ℝ)+1)):=by
  let e(i:ℕ):ℝ:=1/((i:ℝ)+1)
  have ep(i:ℕ):0<e i:=by dsimp [e];positivity
  let X(j:ℕ)(p:s.carrier):=a j • coordinateToEuclidean (s.position p)
  have each(i k:ℕ):∀ᶠ j in (l:Filter ℕ),∃p:s.carrier,dist (X j p) (ρ i • grid k)<ρ i*e i ∧
      (‖N p-m‖<e i ∨ ‖N p+m‖<e i):=by
    have reg:ρ i • grid k∉S:=by
      intro hs
      have zero:ρ i • grid k=0:=iso hs
      exact (smul_ne_zero (rp i).ne' (nz k)) zero
    exact A.flat_plane_eventually_realized_with_normals finer regular hits outside N unit orth flat reg
      (by rw [real_inner_smul_left,gp, mul_zero]) (mul_pos (rp i) (ep i)) (ep i)
  have all(i:ℕ):∀ᶠ j in (l:Filter ℕ),i ≤ j ∧ good i j ∧ a j<ρ i*e i ∧
      ∀k ≤ i,∃p:s.carrier,dist (X j p) (ρ i • grid k)<ρ i*e i ∧ (‖N p-m‖<e i ∨ ‖N p+m‖<e i):=by
    have finite:= (Finset.eventually_all (Finset.range (i+1)) (l:=(l:Filter ℕ))).mpr (fun k _=>each i k)
    have small:=finer (shrinks.eventually (gt_mem_nhds (mul_pos (rp i) (ep i))))
    filter_upwards [finer (eventually_ge_atTop i),event i,small,finite] with j jg good₀ sm old
    exact ⟨jg,good₀,sm,fun k hk=>old k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))⟩
  choose j spec using fun i=>(all i).exists
  have pos(i:ℕ):0<a (j i)/ρ i:=div_pos (A.positive _) (rp i)
  have shrink:Tendsto (fun i=>a (j i)/ρ i) atTop (𝓝 0):=squeeze_zero (fun i=>(pos i).le)
    (fun i=>(div_le_iff₀ (rp i)).mpr (by change a (j i)≤e i*ρ i;rw [mul_comm];exact (spec i).2.2.1.le))
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨j,tendsto_atTop_mono (fun i=>(spec i).1) tendsto_id,fun i=>(spec i).2.1,pos,shrink,?_⟩
  intro i k hk
  obtain ⟨p,hp,normal⟩:=(spec i).2.2.2 k hk
  refine ⟨p,?_,normal⟩
  have cancel:ρ i • ((a (j i)/ρ i) • coordinateToEuclidean (s.position p))=X (j i) p:=by
    rw [smul_smul,show ρ i*(a (j i)/ρ i)=a (j i) by field_simp [(rp i).ne']]
  rw [←cancel,dist_smul₀,Real.norm_eq_abs,abs_of_pos (rp i)] at hp
  exact lt_of_mul_lt_mul_left hp (rp i).le
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.select_equatorial_secondary_scale_diagonal
