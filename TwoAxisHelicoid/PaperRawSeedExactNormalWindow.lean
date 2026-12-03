import TwoAxisHelicoid.PaperActualUniformSinglePlaque
import TwoAxisHelicoid.PaperRetainedNormalSection
import TwoAxisHelicoid.PaperUniformRawNormal

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- Every sufficiently close, prescribed physical normal-fiber point on an original surface extends to a genuine graph over the entire compact subdisk of the limiting plaque, with arbitrarily small height. Both the eventual index set and the allowed initial height are independent of the seed. -/
theorem BlowdownRegularAtlas.original_seed_extends_exactly_on_compact_plaque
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
   {y:E3} (hy:y∈L \ S) :
   let P:=A.patches y hy
   let X:=coordinateToEuclidean ∘ P.position
   let V:=euclideanUnitChartNormal P.position
   ∃ r:ℝ,0<r ∧ r≤1/4096 ∧ ∀ K:Set ℂ,IsCompact K → K⊆ball 0 r → ∀ ε>0,
     ∃ δ:ℝ,0<δ ∧ ∀ᶠ n in (l:Filter ℕ),∀ z∈K,∀ p:s.carrier,∀ t:ℝ,|t|<δ →
       a n • coordinateToEuclidean (s.position p)=X z+t • V z →
       ∃ u:ℂ→ℝ,∃ f:ℂ→s.carrier,ContinuousOn u K ∧ ContinuousOn f K ∧
         u z=t ∧ f z=p ∧ ∀ w∈K,|u w|<ε ∧ a n • coordinateToEuclidean (s.position (f w))=X w+u w • V w := by
  intro P X V
  obtain ⟨r,B,t,rp,rs,_,tp,uniform⟩:=A.uniform_original_sheet_near_compact_chart hN_cont hN_unit hN_perp hfiner regular hits outside hy P
  obtain ⟨d,dp,normals⟩:=A.all_physical_normals_near_regular_point hN_unit hN_perp hfiner regular hits outside hy (by norm_num : (0:ℝ)<1/16)
  have zero:(0:ℂ)∈ball (0:ℂ) (1/4096):=mem_ball_self (by norm_num)
  have cX:ContinuousAt X 0:=coordinateToEuclidean.continuous.continuousAt.comp (P.analytic 0 zero).continuousAt
  have cV:ContinuousAt V 0:=(euclideanUnitChartNormal_contDiffAt (P.analytic 0 zero).contDiffAt (P.regular 0 zero)).continuousAt
  have x0:X 0=y:=P.center
  have smallX:∀ᶠ z in 𝓝 (0:ℂ),dist (X z) y<d/2:=by
    rw [←x0]
    exact cX (ball_mem_nhds _ (half_pos dp))
  have smallV:∀ᶠ z in 𝓝 (0:ℂ),‖V z-V 0‖<1/16:=by
    have h:∀ᶠ w in 𝓝 (0:ℂ),dist (V w) (V 0)<1/16:=cV.preimage_mem_nhds (ball_mem_nhds _ (by norm_num : (0:ℝ)<1/16))
    simpa only [dist_eq_norm] using h
  obtain ⟨R,Rp,Rsub⟩:=Metric.mem_nhds_iff.mp (smallX.and smallV)
  let a₀:=min r R
  have ap:0<a₀:=lt_min rp Rp
  have ar:a₀≤r:=min_le_left _ _
  have aR:a₀≤R:=min_le_right _ _
  refine ⟨a₀,ap,ar.trans rs,?_⟩
  intro K cK sub ε ep
  let h:=min (t/4) (ε/2)
  have hp:0<h:=lt_min (by positivity) (half_pos ep)
  have hr:h<t/2:=(min_le_left _ _).trans_lt (by linarith)
  have he:h<ε:=(min_le_right _ _).trans_lt (half_lt_self ep)
  have dom:K⊆ball 0 r:=sub.trans (ball_subset_ball ar)
  have domP:K⊆ball 0 (1/4096):=dom.trans (ball_subset_ball rs)
  have loc (w:ℂ) (hw:w∈K) : dist (X w) y<d/2 ∧ ‖V w-V 0‖<1/16:=Rsub (ball_subset_ball aR (sub hw))
  have cx:ContinuousOn X K:=fun w hw=>(coordinateToEuclidean.continuous.continuousAt.comp (P.analytic w (domP hw)).continuousAt).continuousWithinAt
  have cv:ContinuousOn V K:=fun w hw=>(euclideanUnitChartNormal_contDiffAt (P.analytic w (domP hw)).contDiffAt (P.regular w (domP hw))).continuousAt.continuousWithinAt
  have uv (w:ℂ) (hw:w∈K):‖V w‖=1:=euclideanUnitChartNormal_unit (P.regular w (domP hw))
  obtain ⟨δ,δp,charts⟩:=uniform K K cK dom cK dom (h/16) (by positivity)
  let η:=min (min δ (d/2)) h
  have ηp:0<η:=lt_min (lt_min δp (half_pos dp)) hp
  have ηδ:η≤δ:=(min_le_left _ _).trans (min_le_left _ _)
  have ηd:η≤d/2:=(min_le_left _ _).trans (min_le_right _ _)
  have ηh:η≤h:=min_le_right _ _
  refine ⟨η,ηp,?_⟩
  filter_upwards [charts,normals] with n chart normals' z hz p τ small seed
  let Y:=fun q:s.carrier=>a n • s.position q
  have eq (q:s.carrier):coordinateToEuclidean (Y q)=a n • coordinateToEuclidean (s.position q):=map_smul _ _ _
  have gap:dist (a n • coordinateToEuclidean (s.position p)) (X z)=|τ|:=by
    rw [seed,dist_eq_norm,show X z+τ • V z-X z=τ • V z by abel,norm_smul,uv z hz,mul_one,Real.norm_eq_abs]
  obtain ⟨G,f,_,matched⟩:=chart z hz p (gap.trans_lt (small.trans_le ηδ))
  have bound:dist (a n • coordinateToEuclidean (s.position p)) y<d:=by
    apply (dist_triangle _ (X z) _).trans_lt
    rw [gap]
    linarith [(loc z hz).1,small.trans_le ηd]
  obtain ⟨u,F,cu,cF,graph⟩:=retained_hits_give_exact_normal_section G (hN_unit p) cK hp hr X V cx cv
      (normals' p bound) (fun w hw=>(loc w hw).2) (by
        intro w hw
        obtain ⟨mem,dst⟩:=matched w hw
        exact ⟨f w,mem,by rw [eq];exact dst⟩)
  have center:p∈G.parameter '' ball 0 t:=⟨0,mem_ball_self tp,G.center⟩
  obtain ⟨ut,fp⟩:=(graph z hz).2.2.2 τ (abs_le.mp (small.le.trans ηh)) p center ((eq p).trans seed)
  exact ⟨u,F,cu,cF,ut.symm,fp.symm,fun w hw=>⟨(abs_le.mpr (graph w hw).1).trans_lt he,
       (eq (F w)).symm.trans (graph w hw).2.2.1⟩⟩

end TwoAxisHelicoid.Paper
