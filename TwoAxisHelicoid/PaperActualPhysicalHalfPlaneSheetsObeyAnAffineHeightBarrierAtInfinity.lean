import TwoAxisHelicoid.PaperAnyLinearPhysicalHeightObeysTheMinimumPrincipleOnActualCompactPieces
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function InnerProductSpace
open scoped Topology RealInnerProductSpace
/-- Exhaust a genuine material sheet by compact polar rectangles. If the two
edge heights have a lower bound and the outer edge has arbitrarily small
negative slope relative to a positive linear height, the same fixed lower
bound holds on the entire unbounded sheet. -/
theorem a_material_half_plane_sheet_with_vanishing_negative_outer_slope_has_bounded_height
    (s:PaperSurface)(h y:E3→L[ℝ]ℝ)(G:ℝ×ℝ→s.carrier)(R b:ℝ)
    (cont:ContinuousOn G (Ici R ×ˢ Icc 0 1))
    (inside:∀T,∀r∈Ioo R T,∀t∈Ioo (0:ℝ) 1,G (r,t)∈interior (G '' (Icc R T ×ˢ Icc 0 1)))
    (ypos:∀r≥R,∀t∈Icc (0:ℝ) 1,0≤y (coordinateToEuclidean (s.position (G (r,t)))))
    (inner:∀t∈Icc (0:ℝ) 1,b≤h (coordinateToEuclidean (s.position (G (R,t)))))
    (edges:∀r≥R,b≤h (coordinateToEuclidean (s.position (G (r,0)))) ∧ b≤h (coordinateToEuclidean (s.position (G (r,1)))))
    (outer:∀δ>0,∃Q:ℝ,∀T≥Q,∀t∈Icc (0:ℝ) 1,
      b≤h (coordinateToEuclidean (s.position (G (T,t))))+δ*y (coordinateToEuclidean (s.position (G (T,t))))):
    ∀r≥R,∀t∈Icc (0:ℝ) 1,b≤h (coordinateToEuclidean (s.position (G (r,t)))):=by
  let X:=coordinateToEuclidean ∘ s.position
  intro r hr t ht
  have perturbed(δ:ℝ)(dp:0<δ):b≤h (X (G (r,t)))+δ*y (X (G (r,t))):=by
    obtain ⟨Q,atQ⟩:=outer δ dp
    let T:=max r Q+1
    have rT:r≤T:=by dsimp [T];linarith only [le_max_left r Q]
    have QT:Q≤T:=by dsimp [T];linarith only [le_max_right r Q]
    let D:Set (ℝ×ℝ):=Icc R T ×ˢ Icc 0 1
    let K:=G '' D
    let L:E3→L[ℝ]ℝ:=h+δ • y
    have compact:IsCompact K:=(isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
      (cont.mono (fun z hz=>⟨hz.1.1,hz.2⟩))
    have atedge(a u:ℝ)(ha:R≤a)(hu:u∈Icc (0:ℝ) 1)(hh:b≤h (X (G (a,u)))):b≤L (X (G (a,u))):=by
      change b≤h _+δ*y _
      exact hh.trans (le_add_of_nonneg_right (mul_nonneg dp.le (ypos a ha u hu)))
    have member(a u:ℝ)(ha:a∈Icc R T)(hu:u∈Icc (0:ℝ) 1):G (a,u)∈K:=⟨(a,u),⟨ha,hu⟩,rfl⟩
    apply every_linear_physical_height_is_bounded_below_by_its_actual_compact_boundary s L compact
      ⟨G (R,t),member R t ⟨le_rfl,hr.trans rT⟩ ht,atedge R t le_rfl ht (inner t ht)⟩ _ _ (member r t ⟨hr,rT⟩ ht)
    intro q hq rim
    obtain ⟨⟨a,u⟩,⟨⟨Ra,aT⟩,⟨zu,uo⟩⟩,rfl⟩:=hq
    by_cases equalR:a=R
    · subst a; exact atedge R u le_rfl ⟨zu,uo⟩ (inner u ⟨zu,uo⟩)
    by_cases equalT:a=T
    · subst a; exact atQ T QT u ⟨zu,uo⟩
    by_cases left:u=0
    · subst u; exact atedge a 0 Ra ⟨by norm_num,by norm_num⟩ (edges a Ra).1
    by_cases right:u=1
    · subst u; exact atedge a 1 Ra ⟨by norm_num,by norm_num⟩ (edges a Ra).2
    exact False.elim (rim (inside T a ⟨lt_of_le_of_ne Ra (Ne.symm equalR),lt_of_le_of_ne aT equalT⟩
      u ⟨lt_of_le_of_ne zu (Ne.symm left),lt_of_le_of_ne uo right⟩))
  by_contra! gap
  let x:=y (X (G (r,t)))
  have xp:0≤x:=ypos r hr t ht
  have pos:0<x+1:=by linarith only [xp]
  let δ:=(b-h (X (G (r,t))))/(x+1)
  have dp:0<δ:=div_pos (sub_pos.mpr gap) pos
  have eq:δ*(x+1)=b-h (X (G (r,t))):=div_mul_cancel₀ _ pos.ne'
  have err:=perturbed δ dp
  change b≤h (X (G (r,t)))+δ*x at err
  linarith only [err,eq,dp]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_material_half_plane_sheet_with_vanishing_negative_outer_slope_has_bounded_height
