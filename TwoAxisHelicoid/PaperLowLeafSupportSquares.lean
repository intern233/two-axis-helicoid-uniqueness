import TwoAxisHelicoid.PaperLowLeafUniformPlanarSections

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Topology Metric Manifold InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace unitInterval

/-- On a regular part of the supporting plane one fixed horizontal
square admits arbitrarily low spanning graphs from the same positive
leaf. All four projected boundary coordinates are exact. -/
theorem BlowdownRegularAtlas.one_sided_leaf_has_arbitrarily_low_support_squares
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) {S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L) {x p:E3} (reg:x∈L \ S) (ns:p∉S)
    (regular:∃ V∈𝓝 p,∃ B:ℝ,∀ᶠ j in atTop,∀ q:s.carrier,a j • coordinateToEuclidean (s.position q)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) q≤B)
    (hits:∀ y∈L,∀ V∈𝓝 y,∀ᶠ j in atTop,∃ q:s.carrier,a j • coordinateToEuclidean (s.position q)∈V)
    (outside:∀ y∉L,∃ V∈𝓝 y,∀ᶠ j in atTop,∀ q:s.carrier,a j • coordinateToEuclidean (s.position q)∉V)
    (P:E3→L[ℝ]ℂ) (T:E3→L[ℝ]ℝ) (split:∀ v:E3,‖v‖≤‖P v‖+|T v|)
    (side:∀ y∈A.leaf x,0<T y) (zero:T p=0) (contact:p∈closure (A.leaf x)) :
    ∃ w:ℝ,0<w ∧ ∀ h:ℝ,0<h → ∃ D:C(unitInterval×unitInterval,E3),
      (∀ z,D z∈A.leaf x ∧ 0<T (D z) ∧ T (D z)<h) ∧
      (∀ t,(P (D (0,t))).re=(P p).re-w ∧ (P (D (1,t))).re=(P p).re+w) ∧
      ∀ t,(P (D (t,0))).im=(P p).im-w ∧ (P (D (t,1))).im=(P p).im+w := by
  obtain ⟨η,ρ,δ,ep,rp,dp,slices⟩:=A.low_one_sided_leaf_uniform_planar_sections finer ns regular hits outside
  let w:=ρ/8
  have wp:0<w:=div_pos rp (by norm_num)
  refine ⟨w,wp,?_⟩
  intro h hp
  let U:=ball p η∩P ⁻¹' ball (P p) (ρ/3)∩T ⁻¹' Iio (min δ (h/8))
  have op:IsOpen U:=(isOpen_ball.inter (isOpen_ball.preimage P.continuous)).inter (isOpen_Iio.preimage T.continuous)
  have pin:p∈U:=⟨⟨mem_ball_self ep,mem_ball_self (by positivity)⟩,by change T p < min δ (h/8);rw [zero];positivity⟩
  obtain ⟨y,uy,yl⟩:=_root_.mem_closure_iff.mp contact _ op pin
  have eqLeaf:A.leaf y=A.leaf x:=(A.leaf_eq_or_disjoint _ _).resolve_right
    (Set.not_disjoint_iff.mpr ⟨y,A.mem_leaf_self _,yl⟩)
  have small:T y < min δ (h/8):=uy.2
  obtain ⟨f,cf,_,graph⟩:=slices y (A.leaf_subset_regular reg yl) uy.1.1 P T split (eqLeaf ▸ side)
    (small.trans_le (min_le_left _ _))
  let lin:=fun s:unitInterval=>w*(2*(s:ℝ)-1)
  have slim (s:unitInterval):|lin s|≤w:=by
    rw [abs_mul,abs_of_pos wp]
    have bd:|2*(s:ℝ)-1|≤1:=abs_le.mpr ⟨by linarith [s.2.1],by linarith [s.2.2]⟩
    simpa only [mul_one] using mul_le_mul_of_nonneg_left bd wp.le
  let patch:=fun z:unitInterval×unitInterval=>P p+Complex.mk (lin z.1) (lin z.2)
  have clin:Continuous lin:=by dsimp [lin];fun_prop
  have cp:Continuous patch:=by
    dsimp [patch]
    exact continuous_const.add (Complex.equivRealProdCLM.symm.continuous.comp ((clin.comp continuous_fst).prodMk (clin.comp continuous_snd)))
  have pinB (z:unitInterval×unitInterval):patch z∈ball (P y) ρ:=by
    have anchor:dist (P y) (P p)<ρ/3:=uy.1.2
    have near:dist (patch z) (P p)≤2*w:=by
      rw [dist_eq_norm]
      change ‖P p+Complex.mk (lin z.1) (lin z.2)-P p‖≤2*w
      rw [add_sub_cancel_left]
      exact (Complex.norm_le_abs_re_add_abs_im _).trans (by change |lin z.1|+|lin z.2|≤2*w;linarith only [slim z.1,slim z.2])
    apply (dist_triangle _ (P p) _).trans_lt
    rw [dist_comm (P p) (P y)]
    dsimp [w] at near
    linarith
  let mk:C(unitInterval×unitInterval,ball (P y) ρ):=⟨fun z=>⟨patch z,pinB z⟩,cp.subtype_mk _⟩
  let D:C(unitInterval×unitInterval,E3):=(⟨f,cf⟩ : C(ball (P y) ρ,E3)).comp mk
  have eq(z:unitInterval×unitInterval):P (D z)=patch z:=(graph (mk z)).2.1
  have z0:lin 0= -w:=by dsimp [lin];ring
  have z1:lin 1=w:=by dsimp [lin];ring
  refine ⟨D,?_,?_,?_⟩
  · intro z
    have leaf:D z∈A.leaf x:=eqLeaf ▸ (graph (mk z)).1
    exact ⟨leaf,side _ leaf,by have low:= (graph (mk z)).2.2;change T (f (mk z))<h;linarith [small.trans_le (min_le_right δ (h/8))]⟩
  · intro t
    rw [eq,eq];change (P p).re+lin 0=(P p).re-w ∧ (P p).re+lin 1=(P p).re+w
    rw [z0,z1];simp only [sub_eq_add_neg,and_self]
  · intro t
    rw [eq,eq];change (P p).im+lin 0=(P p).im-w ∧ (P p).im+lin 1=(P p).im+w
    rw [z0,z1];simp only [sub_eq_add_neg,and_self]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.one_sided_leaf_has_arbitrarily_low_support_squares
