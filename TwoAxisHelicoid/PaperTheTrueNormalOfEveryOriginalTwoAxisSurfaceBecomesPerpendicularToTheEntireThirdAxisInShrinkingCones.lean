import TwoAxisHelicoid.PaperEveryActualSampleApproachingANonzeroThirdAxisPointAtBlowdownHasZeroNormalComponentAlongThatAxis
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function Complex InnerProductSpace
open scoped Topology RealInnerProductSpace
/-- On the original unscaled surface, the normal component in the
third-axis direction is uniformly small over every sufficiently small
neighborhood of either fixed nonzero third-axis point at all sufficiently
small physical scales. -/
theorem every_raw_scale_near_a_fixed_nonzero_third_axis_point_uniformly_annihilates_its_true_normal_component
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    (horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position)
    (t:ℝ)(tn:t≠0)(ε:ℝ)(ep:0<ε):
    ∃δ>0,∀a:ℝ,0<a → a<δ → ∀p:s.carrier,
      dist (a • coordinateToEuclidean (s.position p)) (coordinateToEuclidean ![0,t,0])<δ →
      |N (coordinateToEuclidean (s.position p)) 1|<ε:=by
  by_contra! bad
  let d:=fun n:ℕ=>1/((n:ℝ)+1)
  have dp(n:ℕ):0<d n:=by dsimp [d];positivity
  choose a ap small p near large using fun n:ℕ=>bad (d n) (dp n)
  have sh:Tendsto a atTop (𝓝 0):=squeeze_zero (fun i=>(ap i).le) (fun i=>(small i).le) tendsto_one_div_add_atTop_nhds_zero_nat
  have cent:Tendsto (fun i=>a i • coordinateToEuclidean (s.position (p i))) atTop (𝓝 (coordinateToEuclidean ![0,t,0])):=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _=>dist_nonneg) (fun i=>(near i).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  obtain ⟨k,S,L,l,inc,_,_,_,_,finer,blow,reg,_,outside,⟨A⟩,_⟩:=paper_raw_blowdown_regular_atlas s a ap sh
  obtain ⟨b,un,nl⟩:=norm_one_field_ultrafilter_limit l (fun i=>N (coordinateToEuclidean (s.position (p (k i))))) (fun i=>normal.unit _ ⟨p (k i),rfl⟩)
  have z:=every_limiting_material_normal_above_a_nonzero_point_of_the_third_axis_is_perpendicular_to_that_axis s normal horizontal vertical
    (sh.comp inc.tendsto_atTop) finer A blow reg outside (p ∘ k) tn (cent.comp inc.tendsto_atTop) un nl
  have ev:=((continuous_apply 1).comp surfaceCartesianEquiv.continuous).continuousAt (x:=b)
  have lim:Tendsto (fun i=>|N (coordinateToEuclidean (s.position (p (k i)))) 1|) (l:Filter ℕ) (𝓝 |b 1|):=ev.tendsto.comp nl |>.abs
  have lo:ε≤ |b 1|:=le_of_tendsto_of_tendsto' tendsto_const_nhds lim (fun i=>large (k i))
  simp only [z,abs_zero,not_le_of_gt ep] at lo

/-- A uniform cone about the two actual rays parallel to the common
perpendicular contains only almost vertical tangent planes at large
distance. Both the cone aperture and the threshold may depend on the
requested tolerance. -/
theorem the_original_third_axis_has_uniformly_vanishing_normal_component_in_narrow_outgoing_cones
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    (horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position)
    (ε:ℝ)(ep:0<ε):
    ∃δ>0,∃R>0,∀t:ℝ,R≤ |t| → ∀p:s.carrier,
      dist (coordinateToEuclidean (s.position p)) (coordinateToEuclidean ![0,t,0])<δ*|t| →
      |N (coordinateToEuclidean (s.position p)) 1|<ε:=by
  have sel:=every_raw_scale_near_a_fixed_nonzero_third_axis_point_uniformly_annihilates_its_true_normal_component s normal horizontal vertical
  obtain ⟨u,up,bp⟩:=sel 1 one_ne_zero ε ep
  obtain ⟨v,vp,bn⟩:=sel (-1) (by norm_num) ε ep
  let d:=min u v
  have dp:0<d:=lt_min up vp
  refine ⟨d,dp,2/d,by positivity,?_⟩
  intro t ht p close
  have tp:0< |t|:=lt_of_lt_of_le (by positivity) ht
  have inv:0< |t|⁻¹:=inv_pos.mpr tp
  have small:|t|⁻¹<d:=by
    have h:2≤ |t| *d:=(div_le_iff₀ dp).mp ht
    rw [inv_lt_iff_one_lt_mul₀ tp];linarith
  have res:dist (|t|⁻¹ • coordinateToEuclidean (s.position p))
      (|t|⁻¹ • coordinateToEuclidean ![0,t,0])<d:=by
    rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos inv]
    calc
      _< |t|⁻¹*(d*|t|):=mul_lt_mul_of_pos_left close inv
      _=d:=by field_simp
  by_cases pos:0<t
  · have fixed:|t|⁻¹ • coordinateToEuclidean ![0,t,0]=coordinateToEuclidean ![0,1,0]:=by
      ext i
      fin_cases i <;> simp [coordinateToEuclidean,abs_of_pos pos,pos.ne']
    rw [fixed] at res
    exact bp _ inv (small.trans_le (min_le_left _ _)) p (res.trans_le (min_le_left _ _))
  · have neg:t<0:=lt_of_le_of_ne (le_of_not_gt pos) (fun h=>tp.ne' (by simp [h]))
    have fixed:|t|⁻¹ • coordinateToEuclidean ![0,t,0]=coordinateToEuclidean ![0,-1,0]:=by
      ext i
      fin_cases i <;> simp [coordinateToEuclidean,abs_of_neg neg,neg.ne]
    rw [fixed] at res
    exact bn _ inv (small.trans_le (min_le_right _ _)) p (res.trans_le (min_le_right _ _))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_raw_scale_near_a_fixed_nonzero_third_axis_point_uniformly_annihilates_its_true_normal_component
#print axioms TwoAxisHelicoid.Paper.the_original_third_axis_has_uniformly_vanishing_normal_component_in_narrow_outgoing_cones
