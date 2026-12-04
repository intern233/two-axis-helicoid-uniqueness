import TwoAxisHelicoid.PaperEquatorialActualLeafJets
import TwoAxisHelicoid.PaperParabolicLowRatio
import TwoAxisHelicoid.PaperParabolicGermHessianBound
import TwoAxisHelicoid.PaperParabolicLogSheetGerm
import TwoAxisHelicoid.PaperParabolicLogInverseJets
import TwoAxisHelicoid.PaperEquatorialVanishingLogSlope
import TwoAxisHelicoid.PaperIsolatedLowPhysicalProjection
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex
open scoped ContDiff RealInnerProductSpace

theorem raw_equatorial_log_height_hessian_bound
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
    (P:E3→L[ℝ]ℂ) (np:∀v,‖P v‖≤‖v‖) (split:∀v,‖v‖≤‖P v‖+|inner ℝ v m|)
    (Y:ℂ→E3) (cy:Continuous Y) (leaf:∀z,Y z∈A.leaf m)
    (U:Set ℂ) (op:IsOpen U) (proj:∀z∈U,P (Y z)=Complex.exp z)
    (height:∀z∈U,inner ℝ (Y z) m≤Real.exp (z.re/2)):
    ∃K:ℝ,0<K ∧ ∃T:ℝ,∀z∈U,T<z.re→∀i j,
      |parabolicD i (parabolicD j (fun w=>inner ℝ (Y w) m)) z|≤K*Real.exp z.re:=by
  obtain ⟨reg,_,side,_,_,_,_,_,_⟩:=isolated_origin_normal_original_axis_determines_invariant_nonflat_single_leaf
    s horizontal vertical finer shrinks A iso blowup regular hits outside N nc unit orth m axis flat
  obtain ⟨θ,tp,tilt⟩:=raw_equatorial_log_height_slope_tends_to_zero
    s horizontal vertical finer shrinks A iso blowup regular hits outside N nc unit orth m axis flat (ε:=1) zero_lt_one
  obtain ⟨δ,dp,home⟩:=raw_equatorial_low_physical_projection_local_homeomorph
    s horizontal vertical finer shrinks A iso blowup regular hits outside N nc unit orth m axis flat P np split
  obtain ⟨η,k,ep,kp,patch⟩:=raw_equatorial_centered_leaf_jets s A finer shrinks regular hits outside iso m flat
  obtain ⟨T,_,rat⟩:=parabolic_low_ratio (lt_min tp ep) dp
  let I:Type:={z:ℂ//z∈U ∧ T<z.re}
  let z(i:I):ℂ:=i.val
  let y(i:I):E3:=Y (z i)
  have base(i:I):‖P (y i)‖=Real.exp (z i).re:=by rw [show P (y i)=Complex.exp (z i) from proj _ i.2.1,Complex.norm_exp]
  have yn(i:I):y i≠0:=by
    intro eq
    have b:=base i
    rw [eq,map_zero,norm_zero] at b
    exact (Real.exp_pos _).ne b
  have hp(i:I):0< inner ℝ (y i) m:=(side _ (leaf _)).1
  have h(i:I):inner ℝ (y i) m≤Real.exp ((z i).re/2):=height _ i.2.1
  have cone(i:I):inner ℝ (y i) m<θ*‖y i‖ ∧ inner ℝ (y i) m<δ*‖P (y i)‖ ∧
      inner ℝ (y i) m< (1/2:ℝ)*‖y i‖ ∧ ‖y i‖≤2*Real.exp (z i).re:=by
    obtain ⟨_,r1,r2,r3⟩:=rat (z i).re i.2.2
    have q:Real.exp (z i).re≤‖y i‖:=(base i) ▸ np _
    have sp:=split (y i)
    rw [base i,abs_of_pos (hp i)] at sp
    exact ⟨((h i).trans_lt (r1.trans_le (mul_le_mul_of_nonneg_right (min_le_left θ η) (Real.exp_pos _).le))).trans_le (mul_le_mul_of_nonneg_left q tp.le),by rw [base];exact (h i).trans_lt r2,
      ((h i).trans_lt r3).trans_le (mul_le_mul_of_nonneg_left q (by norm_num)),by linarith [h i,Real.exp_pos (z i).re]⟩
  have near(i:I):|inner ℝ (y i) m|≤η*‖y i‖:=by
    obtain ⟨_,r1,_,_⟩:=rat (z i).re i.2.2
    rw [abs_of_pos (hp i)]
    have q:Real.exp (z i).re≤‖y i‖:=(base i) ▸ np _
    exact (h i).trans (r1.le.trans (mul_le_mul (min_le_right _ _) q (Real.exp_pos _).le ep.le))
  choose B sb center stays tangent speed using fun i:I=>patch (y i) (A.leaf_subset_regular reg (leaf _)) (yn i) (near i)
  let W(i:I):ℂ→E3:=(B i).W
  have bd(i:I):‖W i 0‖≤1:=by
    change ‖(B i).W 0‖≤1
    rw [center,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr (yn i))]
  have JW:UniformSmoothJetsAt W (fun _=>0):=parabolic_normalized_patch_uniform_jets B sb bd
  have lower(i:I)(v:ℂ):k/4*‖v‖≤‖P (fderiv ℝ (W i) 0 v)‖:=by
    apply parabolic_projected_tangent_lower P m (y i) (norm_pos_iff.mpr (yn i)) split (cone i).2.2.1 _ _ (speed i) v
    intro v
    obtain ⟨u,ut,eq⟩:=tangent i v
    have t:=tilt (y i) (leaf _) (cone i).1 u ut
    rw [eq,one_mul] at t
    exact t
  obtain ⟨G,g,J⟩:=parabolic_uniform_log_inverse_jets W JW P (fun i=>(np _).trans (bd i)) m (by positivity:k/4>0) lower
  let hY(w:ℂ):=inner ℝ (Y w) m
  let H(i:I)(t:ℂ):=inner ℝ (W i (G i t)) m
  have germ(i:I):(fun t=>hY (z i+t))=ᶠ[𝓝 0] (fun t=>‖y i‖*H i t):=by
    have leq:A.leaf (y i)=A.leaf m:=(A.leaf_eq_or_disjoint _ _).resolve_right
      (fun bad=>Set.disjoint_left.mp bad (A.mem_leaf_self _) (leaf _))
    exact parabolic_log_sheet_germ _ P m Y cy leaf op proj home i.2.1 (cone i).2.1 (yn i)
      (W i) (sb i).continuousAt (center i) (leq ▸ stays i) (G i) (g i).1 (g i).2.1 (g i).2.2
  obtain ⟨D,Dp,bound⟩:=parabolic_actual_hessian_of_germs z (fun i=>‖y i‖) (fun _=>norm_nonneg _) hY H J germ
  refine ⟨2*D,by positivity,T,?_⟩
  intro p pu pt i j
  let q:I:=⟨p,pu,pt⟩
  exact (bound q i j).trans (by have size:=mul_le_mul_of_nonneg_left (cone q).2.2.2 Dp.le;change D*‖y q‖≤2*D*Real.exp (z q).re;linarith)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_equatorial_log_height_hessian_bound
