import TwoAxisHelicoid.PaperPositiveHeightMaterialSamplesJoinTheirActualAxisAtTheSameBlowdownHeightInTheTrueUpperHalfspace
import TwoAxisHelicoid.PaperOriginalScalesShareRegularPuncturedEquator
import TwoAxisHelicoid.PaperRegularBlowdownNormalWitness

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- The full genuine physical foliation at all blowing-down scales
forces every distant sample in a positive cone to connect on the
original surface to the actual axis at its very same height. The
whole connected component stays in a proportional upper halfspace. -/
theorem in_every_fixed_positive_cone_all_distant_original_samples_join_the_real_axis_in_a_proportional_upper_halfspace
    (s:PaperSurface){m:E3}
    (all:∀(a:ℕ→ℝ) (_shr:Tendsto a atTop (𝓝 0)){l:Ultrafilter ℕ} (_finer:(l:Filter ℕ)≤atTop)
      {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)(_org:(0:E3)∈S)
      (_blow:∀z∈S,∀V∈𝓝 z,∀K:ℝ,∀ᶠ i in atTop,∃q:s.carrier,a i • coordinateToEuclidean (s.position q)∈V ∧ K<surfaceCurvatureScale (fun p=>a i • s.position p) q)
      (_reg:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀q:s.carrier,a i • coordinateToEuclidean (s.position q)∈V→surfaceCurvatureScale (fun p=>a i • s.position p) q≤B)
      (_hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃q:s.carrier,a i • coordinateToEuclidean (s.position q)∈V)
      (_out:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀q:s.carrier,a i • coordinateToEuclidean (s.position q)∉V),
      S=range (fun t:ℝ=>t • m) ∧ ∀c:ℝ,IsFlatBlowdownPlane A m c)
    (b:ℝ→s.carrier)(axis:∀t:ℝ,coordinateToEuclidean (s.position (b t))=t • m):
    let X:=coordinateToEuclidean ∘ s.position
    let h:=fun p=>inner ℝ (X p) m
    ∀κ>0,∃R>0,∀p:s.carrier,R≤‖X p‖→κ*‖X p‖≤h p→
      p∈connectedComponentIn {v:s.carrier|(κ/2)*‖X p‖<h v} (b (h p)):=by
  intro X h κ kp
  by_contra! bad
  choose q far angle miss using fun i:ℕ=>bad ((i:ℝ)+1) (by positivity)
  let a:=fun i:ℕ=>(‖X (q i)‖)⁻¹
  let f:=fun i:ℕ=>a i • X (q i)
  have rp(i:ℕ):0<‖X (q i)‖:=(by positivity:0<(i:ℝ)+1).trans_le (far i)
  have ap(i:ℕ):0<a i:=inv_pos.mpr (rp i)
  have sh:Tendsto a atTop (𝓝 0):=tendsto_inv_atTop_zero.comp (tendsto_atTop_mono
    (fun i=>(by linarith:(i:ℝ)≤(i:ℝ)+1).trans (far i)) tendsto_natCast_atTop_atTop)
  have fn(i:ℕ):‖f i‖=1:=by rw [show f i=a i • X (q i) from rfl,norm_smul,Real.norm_of_nonneg (ap i).le];exact inv_mul_cancel₀ (rp i).ne'
  obtain ⟨φ,P,L,l,inc,_,_,org,_,fine,blow,reg,hits,away,⟨A⟩,_⟩:=paper_raw_blowdown_regular_atlas s a ap sh
  have shr:=sh.comp inc.tendsto_atTop
  obtain ⟨sg,flat⟩:=all (a ∘ φ) shr fine A org blow reg hits away
  obtain ⟨x,_,cv⟩:=norm_one_field_ultrafilter_limit l (f ∘ φ) (fun i=>fn (φ i))
  let c:=inner ℝ x m
  have lim:Tendsto (fun i=>inner ℝ (f (φ i)) m) (l:Filter ℕ) (𝓝 c):=cv.inner tendsto_const_nhds
  have eq(i:ℕ):inner ℝ (f i) m=a i*h (q i):=real_inner_smul_left _ _ _
  have kc:κ≤c:=le_of_tendsto_of_tendsto' tendsto_const_nhds lim (fun i=>by
    rw [eq];change κ≤(‖X (q (φ i))‖)⁻¹*h (q (φ i));rw [←div_eq_inv_mul];exact (le_div_iff₀ (rp _)).mpr (angle _))
  have cpos:0<c:=kp.trans_le kc
  have bc:κ/2<c:=(half_lt_self kp).trans_le kc
  let t:=fun i=>h (q (φ i))
  have axisLim:Tendsto (fun i=>a (φ i) • X (b (t i))) (l:Filter ℕ) (𝓝 (c • m)):=by
    apply (lim.smul tendsto_const_nhds).congr
    intro i
    change inner ℝ (f (φ i)) m • m=a (φ i) • coordinateToEuclidean (s.position (b (t i)))
    rw [axis,smul_smul,eq]
  obtain ⟨i,yes⟩:=(every_original_material_sample_on_one_positive_flat_level_joins_its_real_axial_fiber_in_the_same_true_upper_halfspace
    s shr fine A blow reg hits away cpos bc rfl (flat c) sg (q ∘ φ) (b ∘ t) cv axisLim).exists
  apply miss (φ i)
  have sets:{v:s.carrier|κ/2 < inner ℝ ((a ∘ φ) i • coordinateToEuclidean (s.position v)) m}
        ={v:s.carrier|(κ/2)*‖X (q (φ i))‖<h v}:=by
    ext v
    change κ/2 < inner ℝ (a (φ i) • X v) m ↔ _
    rw [real_inner_smul_left];change κ/2<(‖X (q (φ i))‖)⁻¹*h v ↔ _;rw [←div_eq_inv_mul]
    exact lt_div_iff₀ (rp _)
  rwa [sets] at yes
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.in_every_fixed_positive_cone_all_distant_original_samples_join_the_real_axis_in_a_proportional_upper_halfspace
