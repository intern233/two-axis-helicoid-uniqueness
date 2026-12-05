import TwoAxisHelicoid.PaperARealSegmentBetweenTwoPositiveCrossingsOnAnyOriginalPuncturedTorusHitsTheOtherNormalSide
import TwoAxisHelicoid.PaperFiniteRadialTiltConformalEnd
import TwoAxisHelicoid.TwoAxisLeafDoubleSheet
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- A short material chord directed along the first unit normal contains a second
original point with a nonpositive scalar product with that signed unit normal. -/
theorem an_actual_normal_chord_has_a_material_crossing_with_nonpositive_normal_inner
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    (p q:s.carrier){a t:ℝ}(ap:0<a)(tn:t≠0):
    let X:=coordinateToEuclidean ∘ s.position
    a • X q=a • X p+t • N (X p) →
    ∃w:s.carrier,‖a • X w-a • X p‖≤|t| ∧ inner ℝ (N (X p)) (N (X w))≤0:=by
  intro X eq
  let v:=X q-X p
  have ch:a • v=t • N (X p):=by rw [show v=X q-X p from rfl,smul_sub,eq];abel
  have vEq:v=(a⁻¹*t) • N (X p):=by rw [←smul_smul,←ch,smul_smul,inv_mul_cancel₀ ap.ne',one_smul]
  have unit:‖N (X p)‖=1:=normal.unit _ ⟨p,rfl⟩
  have nn:inner ℝ (N (X p)) (N (X p))=1:=by rw [real_inner_self_eq_norm_sq,unit,one_pow]
  have product(w:s.carrier):(inner ℝ v (N (X p)))*(inner ℝ v (N (X w)))=(a⁻¹*t)^2*inner ℝ (N (X p)) (N (X w)):=by
    rw [vEq,real_inner_smul_left,real_inner_smul_left,nn,mul_one];ring
  have coef:0<(a⁻¹*t)^2:=sq_pos_of_ne_zero (mul_ne_zero (inv_ne_zero ap.ne') tn)
  have size:‖a • v‖=|t|:=by rw [ch,norm_smul,Real.norm_eq_abs,unit,mul_one]
  by_cases sign:inner ℝ (N (X p)) (N (X q))≤0
  · exact ⟨q,by rw [←smul_sub];exact size.le,sign⟩
  have same:0<(inner ℝ v (N (X p)))*(inner ℝ v (N (X q))):=by rw [product];exact mul_pos coef (lt_of_not_ge sign)
  obtain ⟨u,hu,w,hw,sg⟩:=interior_original_material_with_opposite_or_zero_normal_component_between_two_same_sign_spatial_crossings s normal p q same
  change X w=X p+u • v at hw
  change (inner ℝ v (N (X p)))*(inner ℝ v (N (X w)))≤0 at sg
  rw [product] at sg
  refine ⟨w,?_,nonpos_of_mul_nonpos_right sg coef⟩
  rw [hw,smul_add,add_sub_cancel_left,smul_comm a u,norm_smul,Real.norm_of_nonneg hu.1.le,size]
  exact mul_le_of_le_one_left (abs_nonneg t) hu.2.le

/-- At an arbitrary regular double point both signs of its chart normal occur as
actual material limits along the original ultrafilter. -/
theorem both_signed_chart_normals_are_material_limits_at_each_actual_regular_double_point
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    {a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {x:E3}(double:HasDoubleNormalSheets s (N ∘ coordinateToEuclidean ∘ s.position) a l S L x):
    let X:=coordinateToEuclidean ∘ s.position
    let m:=euclideanUnitChartNormal (A.patches x double.1).position 0
    ∃p q:ℕ→s.carrier,
      Tendsto (fun i=>a i • X (p i)) (l:Filter ℕ) (𝓝 x) ∧
      Tendsto (fun i=>a i • X (q i)) (l:Filter ℕ) (𝓝 x) ∧
      Tendsto (fun i=>N (X (p i))) (l:Filter ℕ) (𝓝 m) ∧
      Tendsto (fun i=>N (X (q i))) (l:Filter ℕ) (𝓝 (-m)):=by
  classical
  intro X m
  obtain ⟨p,b,t,cp,ct,ev⟩:=double.2
  let T:=(l:Filter ℕ)
  change Tendsto (fun i=>a i • X (p i)) T (𝓝 x) at cp
  have good:∀ᶠ i in T,∃w:s.carrier,‖a i • X w-a i • X (p i)‖≤|t i| ∧
      inner ℝ (N (X (p i))) (N (X w))≤0:=by
    filter_upwards [ev] with i h
    exact an_actual_normal_chord_has_a_material_crossing_with_nonpositive_normal_inner s normal (p i) (b i) (A.positive i) h.1 h.2
  let w(i:ℕ):=if h:∃q:s.carrier,‖a i • X q-a i • X (p i)‖≤|t i| ∧ inner ℝ (N (X (p i))) (N (X q))≤0 then h.choose else p i
  have data:=good.mono fun i h=>show ‖a i • X (w i)-a i • X (p i)‖≤|t i| ∧ inner ℝ (N (X (p i))) (N (X (w i)))≤0 by
    simpa only [w,dite_eq_left h] using h.choose_spec
  have delta:Tendsto (fun i=>a i • X (w i)-a i • X (p i)) T (𝓝 0):=by
    apply squeeze_zero_norm' (data.mono fun i h=>h.1)
    simpa using ct.abs
  have cw:Tendsto (fun i=>a i • X (w i)) T (𝓝 x):=by
    simpa only [sub_add_cancel,zero_add] using delta.add cp
  obtain ⟨_,unit,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  obtain ⟨u,su,pu⟩:=regular_seq_unit_normal_tendsto unit orth A finer regular hits outside double.1 cp
  obtain ⟨v,sv,wv⟩:=regular_seq_unit_normal_tendsto unit orth A finer regular hits outside double.1 cw
  change Tendsto (fun i=>N (X (p i))) T (𝓝 (u • m)) at pu
  change Tendsto (fun i=>N (X (w i))) T (𝓝 (v • m)) at wv
  have sg:=le_of_tendsto (pu.inner wv) (data.mono fun i h=>h.2)
  have un:‖m‖=1:=euclideanUnitChartNormal_unit ((A.patches x double.1).regular 0 (mem_ball_self (by norm_num)))
  rw [real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,un] at sg
  rcases su with rfl|rfl <;> rcases sv with rfl|rfl <;> norm_num at sg
  · exact ⟨p,w,cp,cw,by simpa using pu,by simpa using wv⟩
  · exact ⟨w,p,cw,cp,by simpa using wv,by simpa using pu⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.both_signed_chart_normals_are_material_limits_at_each_actual_regular_double_point

