import TwoAxisHelicoid.PaperTheFailureOfPrescribedFillingForcesUniformThreeDimensionalWidthOnEveryLargeExactOriginalSphere
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace Manifold ContDiff
/-- One constant works on each exact sphere of every blowdown support of
the original prescribed end. Only upper convergence to the specified
support is used, and neither regularity nor singularity data are required. -/
theorem failure_of_the_prescribed_filling_forces_uniform_affine_width_on_each_exact_sphere_of_every_original_blowdown_support
    (s:PaperSurface){M:Set E3}(hs:s.image=M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {T:ChartedSpace ℂ M}(hT:IsComplexStructureOf M N T)
    (no:letI:=T
      ¬∃W:ChartedSpace ℂ (OnePoint M),letI:=W
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M)):
    ∃d>0,∀{a:ℕ→ℝ}{l:Ultrafilter ℕ},(∀i,0<a i)→Tendsto a (l:Filter ℕ) (𝓝 0)→
      ∀L:Set E3,(∀x∉L,∃V∈𝓝 x,∀ᶠ i in (l:Filter ℕ),∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)→
      ∀r>0,∀v:E3,‖v‖=1→∀c:ℝ,∃x∈L,‖x‖=r ∧ d*r< |inner ℝ x v-c|:=by
  classical
  obtain ⟨δ,dp,B,bp,width⟩:=failure_of_the_prescribed_filling_forces_uniform_width_against_every_affine_plane_on_every_large_exact_original_sphere s hs normal hT no
  refine ⟨δ/2,half_pos dp,?_⟩
  intro a l ap sh L outside r rp v unit c
  let X:=coordinateToEuclidean ∘ s.position
  let Y:=fun i (q:s.carrier)=>a i • X q
  have far:∀ᶠ i in (l:Filter ℕ),B≤r/a i:=by
    filter_upwards [sh.eventually_lt_const (div_pos rp bp)] with i low
    exact (le_div_iff₀ (ap i)).mpr (by nlinarith only [(lt_div_iff₀ bp).mp low])
  have late:∀ᶠ i in (l:Filter ℕ),∃q:s.carrier,‖Y i q‖=r ∧ δ*r< |inner ℝ (Y i q) v-c|:=by
    filter_upwards [far] with i fi
    obtain ⟨q,rad,off⟩:=width (r/a i) fi v unit (c/a i)
    change ‖X q‖=r/a i at rad
    change δ*(r/a i)< |inner ℝ (X q) v-c/a i| at off
    have ari:=ap i
    have hr:a i*(r/a i)=r:=by field_simp
    have hc:a i*(c/a i)=c:=by field_simp
    refine ⟨q,by change ‖a i • X q‖=r;rw [norm_smul,Real.norm_of_nonneg ari.le,rad,hr],?_⟩
    have mul:=mul_lt_mul_of_pos_left off ari
    have lhs:a i*(δ*(r/a i))=δ*r:=by calc
      _ = δ*(a i*(r/a i)):=by ring
      _ = _:=by rw [hr]
    have rhs:a i*|inner ℝ (X q) v-c/a i|=|a i*inner ℝ (X q) v-c|:=by
      calc _ = |a i*(inner ℝ (X q) v-c/a i)|:=by rw [abs_mul,abs_of_pos ari]
           _ = _:=by rw [mul_sub,hc]
    rw [lhs,rhs] at mul
    change δ*r< |inner ℝ (a i • X q) v-c|
    rwa [real_inner_smul_left]
  let _ : Nonempty s.carrier:=s.topologicalType.surjective.nonempty
  let q(i:ℕ):s.carrier:=if h:∃p:s.carrier,‖Y i p‖=r ∧ δ*r< |inner ℝ (Y i p) v-c| then h.choose else Classical.choice inferInstance
  have rows:∀ᶠ i in (l:Filter ℕ),‖Y i (q i)‖=r ∧ δ*r< |inner ℝ (Y i (q i)) v-c|:=late.mono fun i h=>by simpa only [q,dite_eq_left h] using h.choose_spec
  let u(i:ℕ):=Y i (q i)
  have bound:∀ᶠ i in (l:Filter ℕ),u i∈sphere (0:E3) r:=rows.mono fun _ h=>mem_sphere_zero_iff_norm.mpr h.1
  obtain ⟨x,xr,cv⟩:=(isCompact_sphere (0:E3) r).ultrafilter_le_nhds' (l.map u) bound
  have lim:Tendsto u (l:Filter ℕ) (𝓝 x):=cv
  have xl:x∈L:=by
    by_contra miss
    obtain ⟨V,nb,none⟩:=outside x miss
    have inV:∀ᶠ i in (l:Filter ℕ),u i∈V:=lim nb
    obtain ⟨i,hi,empty⟩:=(inV.and none).exists
    exact empty (q i) hi
  have wide:=ge_of_tendsto (((lim.inner (𝕜:=ℝ) (tendsto_const_nhds (x:=v))).sub (tendsto_const_nhds (x:=c))).abs)
    (rows.mono fun _ h=>h.2.le)
  exact ⟨x,xl,mem_sphere_zero_iff_norm.mp xr,lt_of_lt_of_le (by nlinarith only [mul_pos dp rp]:δ/2*r<δ*r) wide⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.failure_of_the_prescribed_filling_forces_uniform_affine_width_on_each_exact_sphere_of_every_original_blowdown_support
