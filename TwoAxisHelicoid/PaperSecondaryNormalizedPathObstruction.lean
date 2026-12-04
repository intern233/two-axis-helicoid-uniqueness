import TwoAxisHelicoid.PaperPositivePathSameFilterClosure

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology NNReal RealInnerProductSpace

/-- Uniform absence of a path in the normalized first limiting leaf
is visible on the first sequence at some definite endpoint tolerance.
The argument passes genuine bounded-speed paths to the same
ultrafilter and uses the exact positive component of the first limit. -/
theorem normalized_original_paths_eventually_excluded_of_no_leaf_path {M:Type*}
    (X:ℕ→M→E3)(l:Ultrafilter ℕ)(finer:(l:Filter ℕ)≤atTop)(L Λ:Set E3)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ j in atTop,∀p:M,X j p∉V)
    (m:E3)(leaf:L∩{w:E3|0 < inner ℝ w m}=Λ)(R:ℝ)(rp:0<R)
    (x y:E3)(K:ℝ≥0)(δ:ℝ)(dp:0<δ)
    (bad:¬∃γ:unitInterval→E3,LipschitzWith K γ ∧ γ 0=x ∧ γ 1=y ∧ ∀t,R • γ t∈Λ):
    ∃ε:ℝ,0<ε ∧ ∀ᶠ j in (l:Filter ℕ),¬∃γ:unitInterval→E3,LipschitzWith K γ ∧
      dist (γ 0) x<ε ∧ dist (γ 1) y<ε ∧
      ∀t,γ t∈range (fun p:M=>R⁻¹ • X j p) ∧ δ ≤ inner ℝ (γ t) m:=by
  by_contra! none
  let L₁:={z:E3|R • z∈L}
  have miss(z:E3)(notin:z∉L₁):∃V∈𝓝 z,∀ᶠ j in atTop,∀p:M,R⁻¹ • X j p∉V:=by
    obtain ⟨W,near,off⟩:=outside _ notin
    let V:=(fun z:E3=>R • z) ⁻¹' W
    have cont:Continuous (fun w:E3=>R • w):=by fun_prop
    refine ⟨V,(cont.continuousAt (x:=z)).preimage_mem_nhds near,?_⟩
    filter_upwards [off] with j away p hit
    apply away p
    change R • (R⁻¹ • X j p)∈W at hit
    simpa only [smul_smul,mul_inv_cancel₀ rp.ne',one_smul] using hit
  have approx(ε:ℝ)(ep:0<ε):∃ᶠ j in (l:Filter ℕ),∃γ:unitInterval→E3,LipschitzWith K γ ∧
      dist (γ 0) x<ε ∧ dist (γ 1) y<ε ∧
      ∀t,γ t∈range (fun p:M=>R⁻¹ • X j p) ∧ δ ≤ inner ℝ (γ t) m:=by
    exact (none ε ep).frequently
  obtain ⟨γ,lip,a,b,ends⟩:=original_positive_lipschitz_path_same_filter_limit (fun j p=>R⁻¹ • X j p)
    l finer L₁ miss (fun v=>inner ℝ v m) (continuous_id.inner continuous_const) x y K δ approx
  apply bad
  refine ⟨γ,lip,a,b,?_⟩
  intro t
  rw [←leaf]
  exact ⟨(ends t).1,by change 0 < inner ℝ (R • γ t) m;rw [real_inner_smul_left];exact mul_pos rp (dp.trans_le (ends t).2)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.normalized_original_paths_eventually_excluded_of_no_leaf_path
