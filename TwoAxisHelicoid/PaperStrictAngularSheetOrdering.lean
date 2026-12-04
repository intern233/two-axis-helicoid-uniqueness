import TwoAxisHelicoid.PaperQuadrantLogEmbedding

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Complex
open scoped Topology

/-- On an embedded multigraph with recurrent angular projection,
successive sheets cannot exchange their vertical order. Positivity and
decay of the sheets to the support plane force strict decrease. -/
theorem positive_decaying_quadrant_sheets_strictly_decrease
    (H:C(Ici (0:ℝ)×Ici (0:ℝ),ℝ))(hp:∀z,0<H z)
    (apart:∀(t u:Ici (0:ℝ)),H (t,⟨(u:ℝ)+1,show 0≤(u:ℝ)+1 from add_nonneg u.2 zero_le_one⟩)≠H (t,u))
    (decay:∀T e:ℝ,0<e→∃N:ℕ,∀z:Ici (0:ℝ)×Ici (0:ℝ),(z.1:ℝ)≤T→(N:ℝ)≤z.2→H z<e):
    ∀(t u:Ici (0:ℝ)),H (t,⟨(u:ℝ)+1,show 0≤(u:ℝ)+1 from add_nonneg u.2 zero_le_one⟩)<H (t,u):=by
  let B:=Ici (0:ℝ)
  let _ :PreconnectedSpace B:=isPreconnected_iff_preconnectedSpace.mp (convex_Ici (𝕜:=ℝ) (0:ℝ)).isPreconnected
  let shift(u:B):B:=⟨(u:ℝ)+1,show 0≤(u:ℝ)+1 from add_nonneg u.2 zero_le_one⟩
  have cs:Continuous shift:=(continuous_subtype_val.add continuous_const).subtype_mk _
  intro t u
  let g(x:B):=H (t,shift x)-H (t,x)
  have cg:Continuous g:=(H.continuous.comp (continuous_const.prodMk cs)).sub
    (H.continuous.comp (continuous_const.prodMk continuous_id))
  have nz(x:B):g x≠0:=sub_ne_zero.mpr (apart t x)
  by_contra! bad
  have up:0<g u:=lt_of_le_of_ne (sub_nonneg.mpr bad) (nz u).symm
  have all(x:B):0<g x:=by
    by_contra! non
    have h:=isPreconnected_range cg
    have zero:(0:ℝ)∈range g:=h.ordConnected.out (mem_range_self x) (mem_range_self u) ⟨non,up.le⟩
    obtain ⟨z,zz⟩:=zero
    exact nz z zz
  let seq(n:ℕ):B:=⟨(u:ℝ)+n,show 0≤(u:ℝ)+n from add_nonneg u.2 n.cast_nonneg⟩
  have mono:∀n:ℕ,H (t,u)≤H (t,seq n):=by
    intro n
    induction n with
    | zero=>simp [seq]
    | succ n ih=>
      have st:shift (seq n)=seq (n+1):=Subtype.ext (by dsimp [shift,seq];push_cast;ring)
      have pr:=sub_pos.mp (all (seq n))
      change H (t,seq n)<H (t,shift (seq n)) at pr
      exact ih.trans (st ▸ pr.le)
  obtain ⟨N,hn⟩:=decay (t:ℝ) (H (t,u)) (hp _)
  exact not_lt_of_ge (mono N) (hn (t,seq N) le_rfl (by change (N:ℝ)≤(u:ℝ)+N;linarith [show 0≤(u:ℝ) from u.2]))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.positive_decaying_quadrant_sheets_strictly_decrease
