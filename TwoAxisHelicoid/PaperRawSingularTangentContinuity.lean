import TwoAxisHelicoid.PaperSingularGraphTangentLimits
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric Topology Function
open scoped Topology ContDiff

/-- Unit vectors in tangent planes of nearby actual filled leaf graphs
of a common positive radius are uniformly close to the central plane. -/
theorem raw_uniform_graphs_tangent_upper_continuity
    {s : PaperSurface} {a : ℕ→ℝ} {l : Ultrafilter ℕ} (finer : (l:Filter ℕ)≤atTop)
    {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (regular : ∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ n in atTop,∀ q:s.carrier,
      a n • coordinateToEuclidean (s.position q)∈V → surfaceCurvatureScale (fun w=>a n • s.position w) q≤B)
    {o:E3} {R d ε:ℝ} (Rp:0<R) (dp:0<d) (ep:0<ε) (Q:RawSingularCenteredGraph A o R) :
    ∀ᶠ p in 𝓝 o, ∀ r:ℝ,d≤r → ∀ P:RawSingularCenteredGraph A p r,∀ v:Fin 3→ℝ,
      v∈(fderiv ℝ P.position 0).range → ‖v‖≤1 →
        ∃ w∈(fderiv ℝ Q.position 0).range,‖v-w‖<ε := by
  classical
  let good (p:E3) := ∀ r:ℝ,d≤r → ∀ P:RawSingularCenteredGraph A p r,∀ v:Fin 3→ℝ,
    v∈(fderiv ℝ P.position 0).range → ‖v‖≤1 → ∃ w∈(fderiv ℝ Q.position 0).range,‖v-w‖<ε
  change ∀ᶠ p in 𝓝 o,good p
  by_contra fail
  have bad : ∃ᶠ p in 𝓝 o, ¬good p := not_eventually.mp fail
  obtain ⟨p,viol,seq⟩ := mem_closure_iff_seq_limit.mp
    ((mem_closure_iff_frequently (s:={p|¬good p})).mpr bad)
  have get (n:ℕ) : ∃ (r:ℝ) (_:d≤r) (P:RawSingularCenteredGraph A (p n) r) (b:ℂ),
      ‖fderiv ℝ P.position 0 b‖≤1 ∧ ∀ w∈(fderiv ℝ Q.position 0).range,ε≤‖fderiv ℝ P.position 0 b-w‖ := by
    have h : ¬good (p n) := viol n
    dsimp [good] at h
    push Not at h
    obtain ⟨r,dr,P,v,⟨b,hb⟩,vb,other⟩ := h
    subst v
    exact ⟨r,dr,P,b,vb,other⟩
  choose r dr P b vbound sep using get
  obtain ⟨σ,B,_,_,limit,equal⟩ := raw_centered_graph_subsequence_has_central_tangent
    finer A regular seq dp Rp dr P Q
  obtain ⟨K,Kp,all⟩ := uniform_cartesian_orthogonal_bounds
  have bb n : ‖b n‖≤2*K := by
    have rp : 0<r n := dp.trans_le (dr n)
    have h := (tilted_filled_graph_derivative_bounds rp (P n).frame (all _ (P n).orthogonal).1
      (all _ (P n).orthogonal).2 (P n).graphData (P n).slope).1 0 (mem_ball_self (by positivity))
    rw [←(P n).position_derivative (mem_ball_self rp)] at h
    exact (h.2.2 (b n)).trans ((mul_le_mul_of_nonneg_left (vbound n) (by positivity)).trans_eq (mul_one _))
  have kp : 0<2*K := by positivity
  obtain ⟨n,hn⟩ := (limit.eventually (ball_mem_nhds B (div_pos ep kp))).exists
  have err := ((fderiv ℝ (P (σ n)).position 0-B).le_opNorm (b (σ n))).trans
    (mul_le_mul_of_nonneg_left (bb (σ n)) (norm_nonneg _))
  have close : ‖fderiv ℝ (P (σ n)).position 0-B‖*(2*K)<ε :=
    (lt_div_iff₀ kp).mp (by simpa only [mem_ball,dist_eq_norm] using hn)
  have inside : B (b (σ n))∈(fderiv ℝ Q.position 0).range :=
    equal ▸ (show B (b (σ n))∈B.range from ⟨_,rfl⟩)
  exact (not_lt_of_ge (sep (σ n) _ inside)) (err.trans_lt close)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_uniform_graphs_tangent_upper_continuity
