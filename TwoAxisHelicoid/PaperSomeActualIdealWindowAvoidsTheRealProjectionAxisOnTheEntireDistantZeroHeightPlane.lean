import TwoAxisHelicoid.PaperTheTwoGenuineOppositeAngularSheetsConvergeToDifferentPrescribedIdealMarks
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace Matrix
open scoped Topology RealInnerProductSpace Manifold ContDiff
/-- A genuine ideal window disjoint from the two transverse ray marks contains
no distant height-zero point with purely real projection. The same window and
cutoff work for the full zero-height level, irrespective of conjugate height. -/
theorem some_actual_ideal_window_excludes_all_far_real_axis_projections_of_the_central_physical_plane
    {M:Set E3}(hm:IsEmbeddedMinimalPuncturedTorus M){N:E3 → E3}(normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S)(ax:x1Axis⊆M)(az:x3Axis⊆M)
    {m u:E3}(tag:(m=e1 ∧ u=e3) ∨ (m=e3 ∧ u=e1))(mu:‖m‖=1)(un:‖u‖=1)(perp:inner ℝ m u=0)
    (P:E3→L[ℝ]ℂ)(pu:P u=1)(ker:∀v:E3,P v=0 ↔ v∈range (fun a:ℝ=>a • m)):
    letI:=S
    ∀(d:OpenPartialHomeomorph M ℂ){r R:ℝ},0<r → r<R → d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M → 
    IsCompact d.sourceᶜ → d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R} → Tendsto (fun p:M=>‖d p‖) (cocompact M) (𝓝 r) → 
    (∀K:Set M,IsCompact K → ∃t>r,∀z:ℂ,r<‖z‖ → ‖z‖<t → d.symm z∉K) → 
    ∃mark:RoundEndIdealCircle r,∃V∈𝓝 (mark:ℂ),∃B:ℝ,0<B ∧ ∀p:M,d p∈V → B≤‖(p:E3)‖ → 
      inner ℝ m (p:E3)=0 → (P (p:E3)).im≠0:=by
  let _:=S
  intro d r R rp rr atlas core target atR cofinal
  have axis(v:E3)(zeroH:inner ℝ m v=0)(realP:(P v).im=0):v=(P v).re • u:=by
    let a:ℝ:=(P v).re
    have ap:P v=(a:ℂ):=Complex.ext rfl (by simpa using realP)
    have z:P (v-a • u)=0:=by rw [map_sub,map_smul,pu,ap];simp
    obtain ⟨k,hk⟩:=(ker _).mp z
    change k • m=v-a • u at hk
    have val:=congrArg (inner ℝ m) hk
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq,mu,one_pow,mul_one,inner_sub_right,real_inner_smul_right,perp,mul_zero,zeroH,sub_zero] at val
    rw [val,zero_smul] at hk
    exact sub_eq_zero.mp hk.symm
  obtain ⟨lines,ends,position,limits,inj⟩:=physical_axis_rays_have_injective_ideal_labels hm normal hS ax az d rp rr atlas core target atR cofinal
  obtain ⟨i,k,_,ui,uk⟩:=the_two_physical_transverse_rays_are_two_distinct_members_of_the_original_ideal_mark_enumeration
    (tag.elim (fun a=>Or.inl ⟨a.1,Or.inl a.2⟩) (fun a=>Or.inr ⟨a.1,Or.inl a.2⟩))
  have third:∃l:Fin 4,l≠i ∧ l≠k:=by fin_cases i <;> fin_cases k <;> decide
  obtain ⟨l,li,lk⟩:=third
  let c:ℂ:=ends l
  let a:ℂ:=ends i
  let b:ℂ:=ends k
  have ca:0<dist c a:=dist_pos.mpr (fun eq=>li (inj (Subtype.ext eq)))
  have cb:0<dist c b:=dist_pos.mpr (fun eq=>lk (inj (Subtype.ext eq)))
  let δ:=min (dist c a) (dist c b)/3
  have dp:0<δ:=div_pos (lt_min ca cb) (by norm_num)
  obtain ⟨A,tail⟩:=eventually_atTop.mp (((limits i).eventually (ball_mem_nhds a dp)).and ((limits k).eventually (ball_mem_nhds b dp)))
  refine ⟨ends l,ball c δ,ball_mem_nhds c dp,max A 1,zero_lt_one.trans_le (le_max_right _ _),?_⟩
  intro p win far hp hz
  have onAxis:((p:E3))=(P (p:E3)).re • u:=axis p hp hz
  let x:ℝ:=(P (p:E3)).re
  have normP:‖(p:E3)‖=|x|:=by
    conv_lhs=>rw [onAxis,norm_smul,un,mul_one,Real.norm_eq_abs]
  have hx:A≤|x|:=(le_max_left A 1).trans (far.trans_eq normP)
  have close:dist (d p) c<δ:=win
  by_cases pos:0≤x
  · have xp:A≤x:=by simpa only [abs_of_nonneg pos] using hx
    have pp:p=lines i x:=Subtype.ext (onAxis.trans ((ui x).trans (position i x).symm))
    have other:dist (d p) a<δ:=by rw [pp];exact (tail x xp).1
    have tri:=dist_triangle c (d p) a
    rw [dist_comm c (d p)] at tri
    dsimp [δ] at other close
    linarith [min_le_left (dist c a) (dist c b)]
  · have xn:A≤ -x:=by simpa only [abs_of_neg (lt_of_not_ge pos)] using hx
    have onNeg:(p:E3)=(-x) • (-u):=by simpa only [neg_smul,smul_neg,neg_neg] using onAxis
    have pp:p=lines k (-x):=Subtype.ext (onNeg.trans ((uk (-x)).trans (position k (-x)).symm))
    have other:dist (d p) b<δ:=by rw [pp];exact (tail (-x) xn).2
    have tri:=dist_triangle c (d p) b
    rw [dist_comm c (d p)] at tri
    dsimp [δ] at other close
    linarith [min_le_right (dist c a) (dist c b)]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.some_actual_ideal_window_excludes_all_far_real_axis_projections_of_the_central_physical_plane
