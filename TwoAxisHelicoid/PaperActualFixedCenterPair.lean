import TwoAxisHelicoid.PaperRecentredNormalHit
import TwoAxisHelicoid.PaperActualRetainedDoublePlaque
import TwoAxisHelicoid.PaperUniformRawNormal

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Metric Filter Topology
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- A genuine double sheet in the moving normals of the original blowdown gives two ordered, distinct hits on the fixed normal line through the limiting point itself, with both heights arbitrarily small. -/
theorem BlowdownRegularAtlas.double_sheet_gives_fixed_center_hits
    {s : PaperSurface} {N : s.carrier → E3}
    (hN_cont : Continuous N) (hN_unit : ∀ q, ‖N q‖ = 1)
    (hN_perp : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L) (hfiner : (l : Filter ℕ) ≤ atTop)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    {y:E3} (hy:y∈L \ S) (double:HasDoubleNormalSheets s N a l S L y) :
    let v:=euclideanUnitChartNormal (A.patches y hy).position 0
    ∀ ε>0,∀ᶠ n in (l:Filter ℕ),∃ p q:s.carrier,∃ b c:ℝ,b<c ∧ |b|<ε ∧ |c|<ε ∧
      a n • coordinateToEuclidean (s.position p)=y+b • v ∧ a n • coordinateToEuclidean (s.position q)=y+c • v := by
  intro v ε ep
  let P:=A.patches y hy
  have vunit:‖v‖=1:=euclideanUnitChartNormal_unit (P.regular 0 (mem_ball_self (by norm_num)))
  obtain ⟨r,B,t,rp,_,_,tp,window⟩:=prescribed_double_sheets_retained_over_compact_plaque hN_cont hN_unit hN_perp A hfiner regular hits outside hy P
  obtain ⟨_,p,q,d,plim,dlim,rel⟩:=double
  let Y:=fun (n:ℕ) (p:s.carrier)=>a n • coordinateToEuclidean (s.position p)
  have qlim:Tendsto (fun n=>Y n (q n)) (l:Filter ℕ) (𝓝 y):=by
    have nd : Tendsto (fun n=>d n • N (p n)) (l:Filter ℕ) (𝓝 0):=by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      have e:(fun n=>‖d n • N (p n)‖)=(fun n=>|d n|):=funext fun n=>by rw [norm_smul,Real.norm_eq_abs,hN_unit,mul_one]
      rw [e]
      simpa using dlim.abs
    have lim:=plim.add nd
    rw [add_zero] at lim
    exact lim.congr' (rel.mono (fun _ h=>h.2.symm))
  obtain ⟨_,_,graphs,_⟩:=window 0 (mem_ball_self rp) p q d (by rw [P.center];exact plim) dlim rel
  obtain ⟨δ,dp,normals⟩:=A.all_physical_normals_near_regular_point hN_unit hN_perp hfiner regular hits outside hy (by norm_num : (0:ℝ)<1/16)
  let h:=min (t/32) (ε/2)
  have hp:0<h:=lt_min (by positivity) (half_pos ep)
  have ht:h<t/16:=(min_le_left _ _).trans_lt (by linarith)
  have he:h<ε:=(min_le_right _ _).trans_lt (half_lt_self ep)
  have nm:0 < min (h/16) δ:=lt_min (by positivity) dp
  filter_upwards [graphs,normals,Metric.tendsto_nhds.mp plim _ nm,Metric.tendsto_nhds.mp qlim _ nm] with n gs ang pc qc
  obtain ⟨G,H,_,_,disj⟩:=gs
  have eq (m:s.carrier):coordinateToEuclidean (a n • s.position m)=Y n m:=map_smul _ _ _
  obtain ⟨p',pm,b,bh,pv⟩:=nearby_plaque_hits_fixed_normal_line G (hN_unit _) hp ht vunit
    (ang _ (lt_of_lt_of_le pc (min_le_right _ _))) (by rw [eq];exact pc.trans_le (min_le_left _ _))
  obtain ⟨q',qm,c,ch,qv⟩:=nearby_plaque_hits_fixed_normal_line H (hN_unit _) hp ht vunit
    (ang _ (lt_of_lt_of_le qc (min_le_right _ _))) (by rw [eq];exact qc.trans_le (min_le_left _ _))
  rw [eq] at pv qv
  have neq:b≠c:=by
    intro same
    have pos:Y n p'=Y n q':=pv.trans ((by rw [same]:y+b • v=y+c • v).trans qv.symm)
    have sc:=congrArg (fun a':E3=>(a n)⁻¹ • a') pos
    simp only [Y,smul_smul,inv_mul_cancel₀ (A.positive n).ne',one_smul] at sc
    have ids:p'=q':=s.closedEmbedding.injective (surfaceCartesianEquiv.symm.injective sc)
    exact Set.disjoint_left.mp disj (image_mono (ball_subset_ball (by linarith : t/8≤t)) pm) (ids ▸ qm)
  rcases lt_or_gt_of_ne neq with ord|ord
  · exact ⟨p',q',b,c,ord,bh.trans_lt he,ch.trans_lt he,pv,qv⟩
  · exact ⟨q',p',c,b,ord,ch.trans_lt he,bh.trans_lt he,qv,pv⟩

end TwoAxisHelicoid.Paper
