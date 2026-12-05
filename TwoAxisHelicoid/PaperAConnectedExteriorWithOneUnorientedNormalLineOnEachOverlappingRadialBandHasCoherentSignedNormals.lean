import TwoAxisHelicoid.PaperEveryActualRegularDoublePointOfAnOriginalBlowdownIsApproachedByBothSignedChartNormals
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric InnerProductSpace
open scoped Topology RealInnerProductSpace

private def nearLine (n m:E3):Prop:=dist n m<1/8 ∨ dist n (-m)<1/8

private lemma nearLine_neg {n m:E3}(h:nearLine n m):nearLine n (-m):=by
  simpa only [nearLine,neg_neg,or_comm] using h

private lemma successive_axes_are_close_up_to_sign {z a b:E3}(p:nearLine z a)(q:nearLine z b):
    dist a b<1/4 ∨ dist a (-b)<1/4:=by
  have common(u v:E3)(hu:dist z u<1/8)(hv:dist z v<1/8):dist u v<1/4:=by
    linarith [dist_triangle u z v,dist_comm u z]
  rcases p with p|p <;> rcases q with q|q
  · exact Or.inl (common _ _ p q)
  · exact Or.inr (common _ _ p q)
  · exact Or.inr (by rw [←dist_neg_neg a (-b),neg_neg];exact common _ _ p q)
  · exact Or.inl (by simpa using common _ _ p q)

private lemma two_bands_admit_signed_axes {v:ℕ→E3}
    (overlap:∀k,∃z:E3,nearLine z (v k) ∧ nearLine z (v (k+1))):
    ∃m:ℕ→E3,(∀k,m k=v k ∨ m k= -v k) ∧ ∀k,dist (m k) (m (k+1))<1/4:=by
  classical
  let m:ℕ→E3:=Nat.rec (v 0) fun k last=>if dist last (v (k+1))<1/4 then v (k+1) else -v (k+1)
  have step(k:ℕ):m (k+1)=if dist (m k) (v (k+1))<1/4 then v (k+1) else -v (k+1):=rfl
  have sg(k:ℕ):m k=v k ∨ m k= -v k:=by
    cases k with
    | zero => exact Or.inl rfl
    | succ k => rw [step];split <;> simp_all
  refine ⟨m,sg,?_⟩
  intro k
  obtain ⟨z,p,q⟩:=overlap k
  have first:nearLine z (m k):=by rcases sg k with h|h <;> rw [h];exact p;exact nearLine_neg p
  have h:=successive_axes_are_close_up_to_sign first q
  rw [step];split <;> tauto

/-- On a connected exterior, the signs of the material normal can be chosen
consistently over all overlapping bands. The center line can turn with radius. -/
theorem connected_exterior_with_moving_flat_normal_lines_has_one_signed_orientation_on_every_band
    {P:Type*}[TopologicalSpace P](T:P→ℝ)(N:P→E3)(ct:Continuous T)(cn:Continuous N)
    (endConnected:IsConnected {p:P|0<T p})
    (center:∀k:ℕ,∃p:P,T p=(k:ℝ)+1/2)
    (v:ℕ→E3)(unit:∀k,‖v k‖=1)
    (band:∀k:ℕ,∀p:P,|T p-k|<1 → dist (N p) (v k)<1/8 ∨ dist (N p) (-v k)<1/8):
    ∃m:ℕ→E3,(∀k,m k=v k ∨ m k= -v k) ∧
      ∀k:ℕ,∀p:P,0<T p → |T p-k|<1 → dist (N p) (m k)<1/8:=by
  classical
  obtain ⟨m,sg,step⟩:=two_bands_admit_signed_axes (v:=v) (by
    intro k
    obtain ⟨p,hp⟩:=center k
    exact ⟨N p,band k p (by rw [hp];simp;norm_num),band (k+1) p (by rw [hp,Nat.cast_add_one];rw [abs_lt];constructor <;> linarith)⟩)
  have unitM(k):‖m k‖=1:=by rcases sg k with h|h <;> simp [h,unit]
  let U (f:ℕ→E3):Set P:=⋃k:ℕ,{p:P| |T p-k|<1 ∧ dist (N p) (f k)<1/8}
  have op(f:ℕ→E3):IsOpen (U f):=isOpen_iUnion fun k=>(isOpen_lt ((ct.sub continuous_const).abs) continuous_const).inter
    (isOpen_lt (cn.dist continuous_const) continuous_const)
  let negM:=fun k=> -m k
  have apart:Disjoint (U m) (U negM):=by
    rw [Set.disjoint_left]
    intro p hp hq
    obtain ⟨i,wi,di⟩:=mem_iUnion.mp hp
    obtain ⟨j,wj,dj⟩:=mem_iUnion.mp hq
    change |T p-i|<1 at wi
    change |T p-j|<1 at wj
    change dist (N p) (m i)<1/8 at di
    change dist (N p) (-m j)<1/8 at dj
    have ij:i≤ j+1:=by
      by_contra! g
      have c:j+2≤ i:=by omega
      have d:(j:ℝ)+2≤ i:=by exact_mod_cast c
      linarith [(abs_lt.mp wi).1,(abs_lt.mp wj).2]
    have ji:j≤ i+1:=by
      by_contra! g
      have c:i+2≤ j:=by omega
      have d:(i:ℝ)+2≤ j:=by exact_mod_cast c
      linarith [(abs_lt.mp wj).1,(abs_lt.mp wi).2]
    have d:dist (m j) (m i)<1/4:=by
      rcases (show j=i ∨ i=j+1 ∨ j=i+1 by omega) with h|h|h
      · simp [h]
      · simpa only [h] using step j
      · simpa only [h,dist_comm (m (i+1)) (m i)] using step i
    have anti:dist (m j) (-m j)=2:=by rw [dist_eq_norm,sub_neg_eq_add,←two_smul ℝ,norm_smul,unitM];norm_num
    linarith [dist_triangle (m j) (m i) (-m j),dist_triangle (m i) (N p) (-m j),dist_comm (m i) (N p)]
  have cover:{p:P|0<T p}⊆U m∪U negM:=by
    intro p hp
    change 0<T p at hp
    let k:=⌊T p⌋₊
    have near:|T p-k|<1:=abs_lt.mpr ⟨by linarith [Nat.floor_le hp.le],by linarith [Nat.lt_floor_add_one (T p)]⟩
    have h:nearLine (N p) (m k):=by
      rcases sg k with h|h <;> rw [h];exact band k p near;exact nearLine_neg (band k p near)
    rcases h with h|h
    · exact Or.inl (mem_iUnion.mpr ⟨k,near,h⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨k,near,h⟩)
  have alt:=endConnected.2.subset_or_subset (op m) (op negM) apart cover
  rcases alt with all|all
  · refine ⟨m,sg,?_⟩
    intro k p hp near
    have h:nearLine (N p) (m k):=by
      rcases sg k with h|h <;> rw [h];exact band k p near;exact nearLine_neg (band k p near)
    exact h.resolve_right fun hn=>Set.disjoint_left.mp apart (all hp) (mem_iUnion.mpr ⟨k,near,hn⟩)
  · refine ⟨negM,fun k=>?_,?_⟩
    · rcases sg k with h|h <;> simp [negM,h]
    · intro k p hp near
      have h:nearLine (N p) (m k):=by
        rcases sg k with h|h <;> rw [h];exact band k p near;exact nearLine_neg (band k p near)
      exact h.resolve_left fun hn=>Set.disjoint_left.mp apart (mem_iUnion.mpr ⟨k,near,hn⟩) (all hp)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.connected_exterior_with_moving_flat_normal_lines_has_one_signed_orientation_on_every_band

