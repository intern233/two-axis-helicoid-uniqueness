import TwoAxisHelicoid.PaperShrinkingWidthInMovingOriginalAffineSlabsForcesZeroOffsetsAndACentralPlanarShellInEachGenuineBlowdown
import TwoAxisHelicoid.PaperEveryAffineSlabContainingAnExactMaterialSphereContainsTheEntireSmallerOriginalMaterialBall
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace

/-- The original surface has an actual blowdown whose support on the
open ring from 1/3 to 3 lies in a plane through the origin. -/
def HasCentralPlanarShellOnSomeGenuineOriginalBlowdown (s:PaperSurface):Prop:=
  ∃(a:ℕ→ℝ)(l:Ultrafilter ℕ)(S L:Set E3), (l:Filter ℕ)≤atTop ∧ Tendsto a atTop (𝓝 0) ∧
    Nonempty (BlowdownRegularAtlas s a l S L) ∧
    (∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      B<surfaceCurvatureScale (fun q=>a i • s.position q) p) ∧
    (∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V→
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B) ∧
    (∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V) ∧
    (∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V) ∧
    ∃n:E3,‖n‖=1 ∧ ∀x∈L,1/3<‖x‖→‖x‖<3→inner ℝ x n=0

/-- Affine directions and offsets can vary independently in the
approximating original shells. One actual blowdown has a central planar
ring if a sequence of these proportional shells has vanishing width. -/
theorem arbitrarily_thin_original_shells_in_moving_affine_slabs_produce_a_central_planar_shell_on_a_genuine_blowdown
    (s:PaperSurface)
    (thin:∀ε>0,∀η>0,∃a:ℝ,0<a ∧ a<η ∧ ∃v:E3,‖v‖=1 ∧ ∃c:ℝ,∀p:s.carrier,
      let y:=a • coordinateToEuclidean (s.position p)
      1/3<‖y‖→‖y‖<3→|inner ℝ y v-c|≤ε):
    HasCentralPlanarShellOnSomeGenuineOriginalBlowdown s:=by
  let e(i:ℕ):ℝ:=1/((i:ℝ)+1)
  have ep(i):0<e i:=by dsimp [e];positivity
  have ez:Tendsto e atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  choose a ap small v vu c slab using fun i:ℕ=>thin (e i) (ep i) (e i) (ep i)
  have sh:Tendsto a atTop (𝓝 0):=squeeze_zero (fun i=>(ap i).le) (fun i=>(small i).le) ez
  obtain ⟨f,S,L,l,inc,_,_,_,_,finer,blow,reg,hits,outside,⟨A⟩,_⟩:=paper_raw_blowdown_regular_atlas s a ap sh
  have sh':Tendsto (a ∘ f) atTop (𝓝 0):=sh.comp inc.tendsto_atTop
  obtain ⟨n,unit,_,_,plane⟩:=shrinking_original_affine_slabs_force_a_central_planar_shell_and_zero_offsets_in_the_same_blowdown
    s finer sh' A blow reg hits outside (v:=v ∘ f) (e:=e ∘ f) (c:=c ∘ f)
    (.of_forall fun i=>vu (f i)) ((ez.comp inc.tendsto_atTop).mono_left finer) (.of_forall fun i=>slab (f i))
  exact ⟨a ∘ f,l,S,L,finer,sh',⟨A⟩,blow,reg,hits,outside,n,unit,plane⟩

/-- The exclusion of a central planar shell on every true blowdown of
this surface forces linear affine width on each sufficiently large
exact original sphere and every moving affine plane. -/
theorem excluding_central_planar_shells_on_all_genuine_blowdowns_forces_uniform_width_on_every_large_exact_original_sphere
    (s:PaperSurface)(excluded:¬ HasCentralPlanarShellOnSomeGenuineOriginalBlowdown s):
    let X:=coordinateToEuclidean ∘ s.position
    ∃δ>0,∃B>0,∀R≥B,∀v:E3,‖v‖=1→∀c:ℝ,∃p:s.carrier,
      ‖X p‖=R ∧ δ*R< |inner ℝ (X p) v-c|:=by
  intro X
  have ring:∃δ>0,∃B>0,∀R≥B,∀v:E3,‖v‖=1→∀c:ℝ,∃p:s.carrier,
      R/3<‖X p‖ ∧ ‖X p‖<3*R ∧ δ*R< |inner ℝ (X p) v-c|:=by
    have obs:¬∀ε>0,∀η>0,∃a:ℝ,0<a ∧ a<η ∧ ∃v:E3,‖v‖=1 ∧ ∃c:ℝ,∀p:s.carrier,
        1/3<‖a • X p‖→‖a • X p‖<3→|inner ℝ (a • X p) v-c|≤ε:=by
      intro thin
      exact excluded (arbitrarily_thin_original_shells_in_moving_affine_slabs_produce_a_central_planar_shell_on_a_genuine_blowdown s thin)
  
    push Not at obs
    obtain ⟨δ,dp,η,ep,fail⟩:=obs
    refine ⟨δ,dp,η⁻¹+1,by positivity,?_⟩
    intro R big v unit c
    have rp:0<R:=(show 0<η⁻¹+1 by positivity).trans_le big
    have ap:=inv_pos.mpr rp
    have small:R⁻¹<η:=(inv_lt_comm₀ rp ep).mpr (by linarith)
    obtain ⟨p,low,high,off⟩:=fail R⁻¹ ap small v unit (R⁻¹*c)
    rw [norm_smul,Real.norm_of_nonneg ap.le,←div_eq_inv_mul] at low high
    rw [real_inner_smul_left,←mul_sub,abs_mul,abs_of_pos ap,←div_eq_inv_mul] at off
    exact ⟨p,by linarith only [(lt_div_iff₀ rp).mp low],(div_lt_iff₀ rp).mp high,(lt_div_iff₀ rp).mp off⟩
  obtain ⟨δ,dp,B,bp,width⟩:=ring
  refine ⟨δ/3,by positivity,3*B,by positivity,?_⟩
  intro R rb v unit c
  obtain ⟨q,_,qr,wide⟩:=width (R/3) (by linarith) v unit c
  by_contra! contained
  have bound:=an_affine_slab_containing_an_exact_original_sphere_contains_the_original_closed_ball s v c (δ/3*R) R contained q (by linarith)
  change δ*(R/3)< |inner ℝ (X q) v-c| at wide
  change |inner ℝ (X q) v-c|≤δ/3*R at bound
  linarith

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.arbitrarily_thin_original_shells_in_moving_affine_slabs_produce_a_central_planar_shell_on_a_genuine_blowdown
#print axioms TwoAxisHelicoid.Paper.excluding_central_planar_shells_on_all_genuine_blowdowns_forces_uniform_width_on_every_large_exact_original_sphere
