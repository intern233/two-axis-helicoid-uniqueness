import TwoAxisHelicoid.PaperOppositePlaqueProbe
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology ContDiff

private theorem negative_product_of_oriented_opposites {τ p q h g:ℝ}
    (one:0<τ*p*h) (two:0<τ*q*g) (opp:p*q<0) : h*g<0 := by
  by_contra! non
  have bad:=mul_nonpos_of_nonneg_of_nonpos (sq_nonneg τ) (mul_nonpos_of_nonpos_of_nonneg opp.le non)
  nlinarith only [mul_pos one two,bad]

private theorem negative_product_of_positive_bridge {h g t:ℝ} (opp:h*g<0) (same:0<t*g):
    h*t<0 := by
  rcases (mul_pos_iff.mp same) with ⟨tp,gp⟩|⟨tn,gn⟩
  · apply mul_neg_of_neg_of_pos _ tp
    by_contra! hn
    exact opp.not_ge (mul_nonneg hn gp.le)
  · apply mul_neg_of_pos_of_neg _ tn
    by_contra! hn
    exact opp.not_ge (mul_nonneg_of_nonpos_of_nonpos hn gn.le)

/-- A sequence of genuine singular plaques whose centers approach from
one strict side separates the central singular point from every late
point of any spatial sequence approaching on that same side. Every
witness spans one fixed ball, regardless of the index of the point. -/
theorem raw_accumulating_side_plaques_separate_tail
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (regular:∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ n in atTop,∀ q:s.carrier,
      a n • coordinateToEuclidean (s.position q)∈V → surfaceCurvatureScale (fun w=>a n • s.position w) q≤B)
    {o:E3} {R d:ℝ} (rp:0<R) (dp:0<d) (Q:RawSingularCenteredGraph A o R)
    {σ:ℝ} (sg:σ=1 ∨ σ= -1) {b:ℕ→E3} (bt:Tendsto b atTop (𝓝 o))
    (bs:∀ n,0<σ*Q.heightGap (b n)) {r:ℕ→ℝ} (dr:∀ n,d≤r n) (P:∀n,RawSingularCenteredGraph A (b n) (r n))
    {y:ℕ→E3} (yt:Tendsto y atTop (𝓝 o)) (ys:∀ᶠ j in atTop,0<σ*Q.heightGap (y j)) :
    ∃ ρ:ℝ,0<ρ ∧ ∀ᶠ j in atTop,∃ n:ℕ,ball o ρ⊆(P n).basePoint ⁻¹' ball (0:ℂ) (r n) ∧
      (P n).heightGap (y j)*(P n).heightGap o<0 := by
  obtain ⟨φ,T,v,seq,orth,v0,ft,fi,hu,hd,cl⟩:=classical_singular_plaque_subsequence dp dr P
  let e:=d/8
  have ep:0<e:=by dsimp [e];positivity
  have sub(n:ℕ):e≤r (φ n):=(by dsimp [e];linarith : e≤d).trans (dr _)
  have germ:=classical_moving_plaque_limit_has_original_germ finer A regular (bt.comp seq.tendsto_atTop) ep rp
    sub (fun n=>P (φ n)) Q orth ft v0 hu hd cl
  let H:=physicalPlaqueGap T v o
  have vc:∀ᶠ z in 𝓝 (0:ℂ),ContinuousAt v z:=Filter.eventually_of_mem (ball_mem_nhds _ ep) (fun z hz=>(cl z hz).1.continuousAt)
  have qc:∀ᶠ z in 𝓝 (0:ℂ),ContinuousAt Q.height z:=Filter.eventually_of_mem (ball_mem_nhds _ rp) (fun z hz=>(Q.graphData z hz).1.continuousAt)
  obtain ⟨τ,_,orient⟩:=coincident_physical_plaque_orientation T Q.frame v Q.height o v0 Q.zero_height vc qc germ
  let V:Set E3:={z|physicalPlaqueParameter T o z∈ball (0:ℂ) e ∧ (Q.heightGap z≠0 → 0<τ*Q.heightGap z*H z)}
  have vn:V∈𝓝 o:=((physicalPlaqueParameter_tends_to_center T o).eventually (ball_mem_nhds _ ep)).and orient
  have test (z:E3) (hz:z∈V):Tendsto (fun n=>(P (φ n)).heightGap z) atTop (𝓝 (H z)):=
    (moving_singular_plaque_coordinates (fun n=>P (φ n)) fi (bt.comp seq.tendsto_atTop) hu tendsto_const_nhds
      (isOpen_ball.mem_nhds hz.1) (cl _ hz.1).1.continuousAt).2
  obtain ⟨ρ,pr,probes⟩:=raw_opposite_point_on_fixed_side_of_all_plaques finer A regular rp dp Q sg
  obtain ⟨z,zv,zs,same⟩:=probes V vn
  have nz:Q.heightGap z≠0:=by intro h;rw [h,mul_zero] at zs;exact lt_irrefl _ zs
  refine ⟨ρ,pr,?_⟩
  filter_upwards [yt.eventually vn,ys] with j yv yp
  have nn:Q.heightGap (y j)≠0:=by intro h;rw [h,mul_zero] at yp;exact lt_irrefl _ yp
  have opp:Q.heightGap (y j)*Q.heightGap z<0:=by
    rcases sg with rfl|rfl
    · simp only [one_mul] at ys yp zs
      exact mul_neg_of_pos_of_neg yp zs
    · simp only [neg_one_mul,neg_pos,neg_lt_zero] at yp zs
      exact mul_neg_of_neg_of_pos yp zs
  have negative:=negative_product_of_oriented_opposites (yv.2 nn) (zv.2 nz) opp
  have nlim:∀ᶠ n in atTop,(P (φ n)).heightGap (y j)*(P (φ n)).heightGap z<0:=
    ((test _ yv).mul (test _ zv)).eventually (isOpen_Iio.mem_nhds negative)
  have bnear:∀ᶠ n in atTop,b (φ n)∈ball o ρ:=(bt.comp seq.tendsto_atTop).eventually (ball_mem_nhds _ pr)
  obtain ⟨n,ng,inb⟩:=(nlim.and bnear).exists
  obtain ⟨span,good⟩:=same _ inb _ (dr _) (P _) (bs _)
  exact ⟨φ n,span,negative_product_of_positive_bridge ng good⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_accumulating_side_plaques_separate_tail
