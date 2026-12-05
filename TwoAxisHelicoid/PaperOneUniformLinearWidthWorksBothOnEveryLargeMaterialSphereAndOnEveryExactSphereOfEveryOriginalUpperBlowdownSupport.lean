import TwoAxisHelicoid.PaperExcludingCentralPlanarShellsOfEveryGenuineBlowdownForcesUniformAffineWidthOnEveryLargeExactPhysicalSphere
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace

/-- Width at all late original radii transfers to every single radius in
every upper set limit. Only upper set convergence along the chosen filter
is needed for this transfer. -/
theorem affine_width_on_all_large_exact_original_spheres_forces_affine_width_on_all_exact_spheres_of_each_upper_blowdown_support
    (s:PaperSurface){δ B:ℝ}(dp:0<δ)(bp:0<B)
    (width:∀R≥B,∀v:E3,‖v‖=1→∀c:ℝ,∃p:s.carrier,
      ‖coordinateToEuclidean (s.position p)‖=R ∧ δ*R< |inner ℝ (coordinateToEuclidean (s.position p)) v-c|):
    ∀{a:ℕ→ℝ}{l:Ultrafilter ℕ},(∀i,0<a i)→Tendsto a (l:Filter ℕ) (𝓝 0)→
      ∀L:Set E3,(∀x∉L,∃V∈𝓝 x,∀ᶠ i in (l:Filter ℕ),∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)→
      ∀r>0,∀v:E3,‖v‖=1→∀c:ℝ,∃x∈L,‖x‖=r ∧ δ/2*r< |inner ℝ x v-c|:=by
  classical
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

/-- A single positive constant controls every affine plane on every large
original sphere and every positive-radius sphere in every upper support,
assuming just that no genuine original blowdown has a central planar shell. -/
theorem excluding_central_planar_shells_forces_one_uniform_width_on_all_large_original_spheres_and_all_exact_spheres_in_all_upper_blowdowns
    (s:PaperSurface)(excluded:¬ HasCentralPlanarShellOnSomeGenuineOriginalBlowdown s):
    ∃d>0,(∃B>0,∀R≥B,∀v:E3,‖v‖=1→∀c:ℝ,∃p:s.carrier,
        ‖coordinateToEuclidean (s.position p)‖=R ∧ d*R< |inner ℝ (coordinateToEuclidean (s.position p)) v-c|) ∧
      ∀{a:ℕ→ℝ}{l:Ultrafilter ℕ},(∀i,0<a i)→Tendsto a (l:Filter ℕ) (𝓝 0)→
      ∀L:Set E3,(∀x∉L,∃V∈𝓝 x,∀ᶠ i in (l:Filter ℕ),∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)→
      ∀r>0,∀v:E3,‖v‖=1→∀c:ℝ,∃x∈L,‖x‖=r ∧ d*r< |inner ℝ x v-c|:=by
  obtain ⟨δ,dp,B,bp,width⟩:=excluding_central_planar_shells_on_all_genuine_blowdowns_forces_uniform_width_on_every_large_exact_original_sphere s excluded
  refine ⟨δ/2,half_pos dp,⟨B,bp,?_⟩,affine_width_on_all_large_exact_original_spheres_forces_affine_width_on_all_exact_spheres_of_each_upper_blowdown_support s dp bp width⟩
  intro R rb v unit c
  obtain ⟨p,pr,wide⟩:=width R rb v unit c
  exact ⟨p,pr,lt_trans (mul_lt_mul_of_pos_right (half_lt_self dp) (bp.trans_le rb)) wide⟩

/-- Even one coplanar exact sphere in any upper support yields an actual
central planar shell of some genuine blowdown of the same surface. -/
theorem one_affine_exact_sphere_in_any_upper_original_support_produces_a_central_planar_shell_on_some_genuine_blowdown
    (s:PaperSurface){a:ℕ→ℝ}{l:Ultrafilter ℕ}(ap:∀i,0<a i)(sh:Tendsto a (l:Filter ℕ) (𝓝 0))
    {L:Set E3}(outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in (l:Filter ℕ),∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {r:ℝ}(rp:0<r){v:E3}(unit:‖v‖=1){c:ℝ}(plane:∀x∈L,‖x‖=r→inner ℝ x v=c):
    HasCentralPlanarShellOnSomeGenuineOriginalBlowdown s:=by
  by_contra excluded
  obtain ⟨d,dp,_,escape⟩:=excluding_central_planar_shells_forces_one_uniform_width_on_all_large_original_spheres_and_all_exact_spheres_in_all_upper_blowdowns s excluded
  obtain ⟨x,xl,xr,off⟩:=escape ap sh L outside r rp v unit c
  rw [plane x xl xr,sub_self,abs_zero] at off
  exact off.not_ge (mul_pos dp rp).le
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.affine_width_on_all_large_exact_original_spheres_forces_affine_width_on_all_exact_spheres_of_each_upper_blowdown_support
#print axioms TwoAxisHelicoid.Paper.excluding_central_planar_shells_forces_one_uniform_width_on_all_large_original_spheres_and_all_exact_spheres_in_all_upper_blowdowns
#print axioms TwoAxisHelicoid.Paper.one_affine_exact_sphere_in_any_upper_original_support_produces_a_central_planar_shell_on_some_genuine_blowdown
