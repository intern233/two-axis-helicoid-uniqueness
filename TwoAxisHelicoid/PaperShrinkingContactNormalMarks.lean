import TwoAxisHelicoid.PaperRawPolarHighFluxTangentMarks
import TwoAxisHelicoid.PaperConicalNormalResidual
import TwoAxisHelicoid.PaperPhysicalLipschitzPathFlux

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace NNReal

/-- Escaping polar marks for the original positive leaf also carry
physical witnesses for the conical tangent normal. -/
theorem raw_shrinking_polar_marks_with_actual_normal_residual
    (s:PaperSurface) (horizontal:∀ t:ℝ, (![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀ t:ℝ, (![0,0,t]:Fin 3→ℝ)∈range s.position)
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    (shrinks:Tendsto a atTop (𝓝 0)) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L) (iso:S⊆{0})
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular:∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ x∈L,∀ V∈𝓝 x,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ x∉L,∃ V∈𝓝 x,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    (N:s.carrier→E3) (nc:Continuous N) (unit:∀ q,‖N q‖=1)
    (orth:∀ q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    (m:E3) (axis:m=e1 ∨ m=e3) (flat:IsFlatBlowdownPlane A m 0)

    : ∃(κ:ℝ)(ρ:ℕ→ℝ)(y:ℕ→E3)(v:E3),0<κ ∧ κ<1 ∧ (∀i,0<ρ i) ∧ Tendsto ρ atTop (𝓝 0) ∧
      (∀i,‖y i‖=1 ∧ ρ i • y i∈L) ∧ ‖v‖=1 ∧ Tendsto y atTop (𝓝 v) ∧
      κ ≤ inner ℝ v m ∧
      (∀i:ℕ,∀ᶠ j in (l:Filter ℕ),∃p:s.carrier,
        dist (a j • coordinateToEuclidean (s.position p)) (ρ i • y i)<ρ i/((i:ℝ)+1) ∧
        ‖(m-κ • y i)-unorientedNormalProj (N p) (m-κ • y i)‖<1/((i:ℝ)+1)) ∧ ∀i:ℕ,¬∃γ:unitInterval→E3,LipschitzWith (i:ℝ≥0) γ ∧
        γ 0=y i ∧ γ 1=m ∧ ∀t,ρ i • γ t∈A.leaf m:=by
  obtain ⟨φ,Z,F,b,emb,ran,geo,an,rep,ct,base,_⟩:=raw_normal_original_axis_global_axis_normalized_flux
    s horizontal vertical finer shrinks A iso blowup regular hits outside N nc unit orth m axis flat
  obtain ⟨η,ep,unb⟩:=raw_isolated_axis_polar_marks_with_conical_contact
    s horizontal vertical finer shrinks A iso blowup regular hits outside N nc unit orth m axis flat Z F φ b emb ran geo an rep ct
  obtain ⟨reg,_,side,_,_,_,_,_,_⟩:=isolated_origin_normal_original_axis_determines_invariant_nonflat_single_leaf
    s horizontal vertical finer shrinks A iso blowup regular hits outside N nc unit orth m axis flat
  let e(i:ℕ):ℝ:=1/((i:ℝ)+1)
  have ep₀(i:ℕ):0<e i:=by dsimp [e];positivity
  let κ:=min (η/2) (1/2:ℝ)
  have kp:0<κ:=lt_min (half_pos ep) (by norm_num)
  have ke:κ<η:=(min_le_left _ _).trans_lt (half_lt_self ep)
  have k1:κ<1:=(min_le_right _ _).trans_lt (by norm_num)
  have e1(i:ℕ):e i≤1:=by dsimp [e];rw [div_le_iff₀ (by positivity)];simp
  choose w mem nonzero smallW direction drift _ angles using fun i:ℕ=>
    unb κ kp ke (e i) (ep₀ i) (e1 i) (4*(i:ℝ)+1) (8*((i:ℝ)+1)) (by positivity)
  have norm(i:ℕ):‖w i‖≤e i:=(smallW i).le
  let R(i:ℕ):=‖w i‖
  have rp(i:ℕ):0<R i:=norm_pos_iff.mpr (by
    intro eq
    have h:=(side _ (mem i)).1
    rw [eq,inner_zero_left] at h
    exact lt_irrefl _ h)
  have small:Tendsto R atTop (𝓝 0):=squeeze_zero (fun i=>(rp i).le) norm tendsto_one_div_add_atTop_nhds_zero_nat
  let y(i:ℕ):=(R i)⁻¹ • w i
  have unitY(i:ℕ):‖y i‖=1:=by
    rw [show y i=(R i)⁻¹ • w i from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (rp i))]
    exact inv_mul_cancel₀ (rp i).ne'
  have tag(i:ℕ):R i • y i=w i:=smul_inv_smul₀ (rp i).ne' _
  have high(i:ℕ):κ ≤ inner ℝ (y i) m:=by
    change κ ≤ inner ℝ ((R i)⁻¹ • w i) m
    rw [real_inner_smul_left,←div_eq_inv_mul]
    exact (le_div_iff₀ (rp i)).mpr (by have h:=direction i;change 0 < inner ℝ (w i) m-κ*‖w i‖ at h;dsimp [R];linarith)
  have fail(i:ℕ):¬∃γ:unitInterval→E3,LipschitzWith (i:ℝ≥0) γ ∧ γ 0=y i ∧ γ 1=m ∧ ∀t,R i • γ t∈A.leaf m:=by
    rintro ⟨γ,lip,a,v,inside⟩
    let Y(t:unitInterval):=R i • γ t
    have yl:LipschitzWith (‖R i‖₊*(i:ℝ≥0)) Y:=LipschitzWith.of_dist_le_mul (fun t u=>by
      change dist (R i • γ t) (R i • γ u)≤_
      rw [dist_smul₀]
      exact (mul_le_mul_of_nonneg_left (lip.dist_le_mul t u) (norm_nonneg _)).trans_eq
        (by simp only [NNReal.coe_mul,coe_nnnorm];ring))
    have h:=embedded_disk_flux_along_lipschitz_physical_path Z F φ m b flat.1 emb geo an rep Y yl (fun t=>ran ▸ inside t)
    have y0:Y 0=w i:=by change R i • γ 0=w i;rw [a,tag]
    have y1:Y 1=R i • m:=by change R i • γ 1=R i • m;rw [v]
    rw [y0,y1,base _ (rp i),zero_sub,abs_neg,NNReal.coe_mul,coe_nnnorm,Real.norm_eq_abs,abs_of_pos (rp i),NNReal.coe_natCast] at h
    have r1:R i≤1:=(norm i).trans (by change 1/((i:ℝ)+1)≤1;rw [div_le_iff₀ (by positivity)];simp)
    linarith [drift i,mul_le_mul_of_nonneg_right r1 (Nat.cast_nonneg (α:=ℝ) i)]
  obtain ⟨v,vs,ψ,mono,cv⟩:=(isCompact_sphere (0:E3) 1).tendsto_subseq
    (fun n=>show y n∈sphere (0:E3) 1 from by simpa only [mem_sphere,dist_zero_right] using unitY n)
  have mark(i:ℕ):∀ᶠ j in (l:Filter ℕ),∃p:s.carrier,
      dist (a j • coordinateToEuclidean (s.position p)) (R i • y i)<R i/((i:ℝ)+1) ∧
      ‖(m-κ • y i)-unorientedNormalProj (N p) (m-κ • y i)‖<1/((i:ℝ)+1):=by
    rw [tag]
    have rg:=A.leaf_subset_regular reg (mem i)
    have eq:κ • y i=(κ/‖w i‖) • w i:=by rw [show y i=(R i)⁻¹ • w i from rfl,smul_smul];rfl
    have bd:=A.normal_residual_of_all_tangents rg _ (by positivity) (angles i)
    have finerBound:(4:ℝ)/(8*((i:ℝ)+1))<1/((i:ℝ)+1):=by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)];nlinarith [Nat.cast_nonneg (α:=ℝ) i]
    rw [eq]
    exact A.physical_marks_of_normal_residual finer rg regular hits outside N unit orth _ (bd.trans_lt finerBound) (div_pos (rp i) (by positivity))
  have upper:κ ≤ inner ℝ v m:=ge_of_tendsto (cv.inner tendsto_const_nhds) (.of_forall fun n=>high (ψ n))
  refine ⟨κ,R ∘ ψ,y ∘ ψ,v,kp,k1,fun _=>rp _,small.comp mono.tendsto_atTop,fun i=>⟨unitY _,?_⟩,
    by simpa only [mem_sphere,dist_zero_right] using vs,cv,upper,?_,?_⟩
  · change R (ψ i) • y (ψ i)∈L
    rw [tag]
    exact (A.leaf_subset_regular reg (mem _)).1
  · intro i
    have le:(i:ℝ)+1≤(ψ i:ℝ)+1:=by exact_mod_cast Nat.add_le_add_right (show i≤ψ i from mono.le_apply) 1
    filter_upwards [mark (ψ i)] with j data
    obtain ⟨p,dist,ori⟩:=data
    exact ⟨p,dist.trans_le (div_le_div_of_nonneg_left (rp _).le (by positivity) le),
      ori.trans_le (div_le_div_of_nonneg_left zero_le_one (by positivity) le)⟩
  · rintro i ⟨γ,lip,a,v,im⟩
    exact fail (ψ i) ⟨γ,lip.weaken (by exact_mod_cast (show i≤ψ i from mono.le_apply)),a,v,im⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_shrinking_polar_marks_with_actual_normal_residual
