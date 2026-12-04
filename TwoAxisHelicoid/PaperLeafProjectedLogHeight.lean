import TwoAxisHelicoid.PaperCompactLeafPhysicalHeightSlope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Topology Metric Manifold InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

private theorem projected_speed_controls_intrinsic_speed {u m:E3} (unit:‖m‖=1)
    {k:ℝ} (small:k≤1/2) (slope:|inner ℝ u m|≤k*‖u‖) :
    ‖u‖≤2*‖u-(inner ℝ u m) • m‖ := by
  have tri:=norm_add_le (u-(inner ℝ u m) • m) ((inner ℝ u m) • m)
  rw [sub_add_cancel,norm_smul,Real.norm_eq_abs,unit,mul_one] at tri
  linarith [mul_le_mul_of_nonneg_right small (norm_nonneg u)]

/-- Near a regular compact set, any low one-sided leaf path has logarithmic
height variation controlled by its planar projected speed. In particular a
finite-speed horizontal lift cannot reach the support plane in finite time. -/
theorem BlowdownRegularAtlas.compact_one_sided_leaf_log_height_along_projected_paths
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) {S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L) {K:Set E3} (kc:IsCompact K) (ks:Disjoint K S)
    (regular:∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ y∈L,∀ V∈𝓝 y,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ y∉L,∃ V∈𝓝 y,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V) :
    ∃ U:Set E3,IsOpen U ∧ K⊆U ∧ ∃ C:ℝ,0<C ∧
      ∀ {x:E3},x∈L \ S → ∀ m:E3,‖m‖=1 → (∀ z∈A.leaf x,0 < inner ℝ z m) →
      ∀ (γ:ℝ→E3) (v:ℝ→Fin 3→ℝ) (P Q V:ℝ),
      (∀ t∈Icc P Q,γ t∈A.leaf x ∩ U ∧ C*inner ℝ (γ t) m≤1/2 ∧
        v t∈A.tangentPlane (γ t) ∧ HasDerivWithinAt γ (coordinateToEuclidean (v t)) (Icc P Q) t ∧
        ‖coordinateToEuclidean (v t)-(inner ℝ (coordinateToEuclidean (v t)) m) • m‖≤V) →
      ∀ p∈Icc P Q,∀ q∈Icc P Q,
        |Real.log (inner ℝ (γ q) m)-Real.log (inner ℝ (γ p) m)|≤2*C*V*|q-p| := by
  obtain ⟨U,op,inc,C,cp,bounds⟩:=A.compact_uniform_one_sided_leaf_height_slope finer kc ks regular hits outside
  refine ⟨U,op,inc,C,cp,?_⟩
  intro x reg m unit positive γ v P Q V track p ph q qh
  let h (t:ℝ):=inner ℝ (γ t) m
  let D (t:ℝ):=inner ℝ (coordinateToEuclidean (v t)) m
  have gj(t:ℝ)(ht:t∈Icc P Q):γ t∈A.leaf x:=(track t ht).1.1
  have pos(t:ℝ)(ht:t∈Icc P Q):0<h t:=positive _ (gj t ht)
  have der(t:ℝ)(ht:t∈Icc P Q):HasDerivWithinAt (Real.log ∘ h) (D t/h t) (Icc P Q) t:=by
    let T:=innerSL ℝ m
    have act(z:E3):T z=inner ℝ z m:=by change inner ℝ m z=inner ℝ z m;exact real_inner_comm _ _
    have eq:T ∘ γ=h :=funext (fun u=>act (γ u))
    have dh:=T.hasFDerivAt.comp_hasDerivWithinAt t (track t ht).2.2.2.1
    rw [eq,act] at dh
    exact dh.log (pos t ht).ne'
  have bd(t:ℝ)(ht:t∈Icc P Q):‖D t/h t‖≤2*C*V:=by
    obtain ⟨inU,small,tan,_,spd⟩:=track t ht
    have leafEq:A.leaf (γ t)=A.leaf x:=(A.leaf_eq_or_disjoint _ _).resolve_right
      (Set.not_disjoint_iff.mpr ⟨γ t,A.mem_leaf_self _,inU.1⟩)
    have hz:=pos t ht
    have grad:=bounds (γ t) ⟨A.leaf_subset_regular reg inU.1,inU.2⟩ m (leafEq ▸ positive) (v t) tan
    have un:=projected_speed_controls_intrinsic_speed unit small grad
    rw [Real.norm_eq_abs,abs_div,abs_of_pos hz]
    apply (div_le_iff₀ hz).mpr
    change |inner ℝ (coordinateToEuclidean (v t)) m|≤2*C*V*h t
    have hCh:0≤C*h t:=mul_nonneg cp.le hz.le
    apply grad.trans
    calc C*h t*‖coordinateToEuclidean (v t)‖
        ≤ C*h t*(2*V) := mul_le_mul_of_nonneg_left (un.trans (mul_le_mul_of_nonneg_left spd (by norm_num))) hCh
      _ = 2*C*V*h t := by ring
  exact (convex_Icc P Q).norm_image_sub_le_of_norm_hasDerivWithin_le der bd ph qh

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.compact_one_sided_leaf_log_height_along_projected_paths
