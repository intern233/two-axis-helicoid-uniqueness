import TwoAxisHelicoid.NormalGraphEquationBounds

set_option maxHeartbeats 900000
noncomputable section
namespace TwoAxisHelicoid.Paper
open InnerProductSpace
open Set Metric Filter Topology Complex Function Matrix
open scoped ContDiff Topology

/-- On a compact subset of a regular harmonic conformal chart, sufficiently small real height and first derivative preserve strict positivity of the Gram determinant. -/
theorem compact_normal_graph_positive_gram {X : ℂ → Fin 3 → ℝ} {Ω K : Set ℂ}
    (op : IsOpen Ω) (kc : IsCompact K) (sub : K ⊆ Ω)
    (geometry : ∀ z∈Ω,(∀ j,HarmonicAt (fun w => X w j) z) ∧
      ConformalCoordinateDerivatives X z ∧ Injective (fderiv ℝ X z)) :
    ∃ δ:ℝ,0<δ ∧ ∀ z∈K,∀ u:ℂ→ℝ,DifferentiableAt ℝ u z →
      |u z|+‖fderiv ℝ u z‖<δ → 0<coordinateGram (fun w=>X w+u w • harmonicChartNormal X w) z := by
  classical
  have localReg (z:ℂ) (hz:z∈Ω):∀ᶠ w in 𝓝 z,(∀ j,HarmonicAt (fun p=>X p j) w) ∧
      ConformalCoordinateDerivatives X w ∧ Injective (fderiv ℝ X w) :=
    Filter.eventually_of_mem (op.mem_nhds hz) (fun w hw=>geometry w hw)
  have ax (z:ℂ) (hz:z∈Ω):AnalyticAt ℝ X z:=
    analyticAt_pi_iff.mpr fun j=>_root_.HarmonicAt.analyticAt ((geometry z hz).1 j)
  have sx : ContDiffOn ℝ ∞ X Ω := fun z hz=>(ax z hz).contDiffAt.contDiffWithinAt
  have sn : ContDiffOn ℝ ∞ (harmonicChartNormal X) Ω := fun z hz=>
    (harmonicChartNormal_data (ax z hz) (geometry z hz).2.1 (geometry z hz).2.2).1.contDiffAt.contDiffWithinAt
  have partialC {f:ℂ→Fin 3→ℝ} (sm:ContDiffOn ℝ ∞ f Ω) (v:ℂ):
      ContinuousOn (fun z=>planePartial v f z) Ω :=
    (sm.continuousOn_fderiv_of_isOpen op (by simp)).clm_apply continuousOn_const
  have dotC {f h:ℂ→Fin 3→ℝ} (cf:ContinuousOn f Ω) (ch:ContinuousOn h Ω):
      ContinuousOn (fun z=>f z ⬝ᵥ h z) Ω := continuousOn_finsetSum _ fun i _=>
    ((continuous_apply i).comp_continuousOn cf).mul ((continuous_apply i).comp_continuousOn ch)
  let g:=normalGraphChartMetric X
  let b:=normalGraphChartShapeB X
  let c:=normalGraphChartShapeC X
  have cg:ContinuousOn g Ω:=dotC (partialC sx 1) (partialC sx 1)
  have cb:ContinuousOn b Ω:=(dotC (partialC sn 1) (partialC sx 1)).neg
  have cc:ContinuousOn c Ω:=(dotC (partialC sn 1) (partialC sx I)).neg
  have gp (z:ℂ) (hz:z∈Ω):0<g z:=(harmonic_chart_weingarten_frame (localReg z hz)).metric_pos
  let T:=ℝ × ℝ × ℝ
  let G:=fun q:K × T =>
    normalGraphE (g q.1) (b q.1) (c q.1) q.2.1 q.2.2.1 q.2.2.2 *
    normalGraphG (g q.1) (b q.1) (c q.1) q.2.1 q.2.2.1 q.2.2.2 -
    normalGraphF (g q.1) (b q.1) (c q.1) q.2.1 q.2.2.1 q.2.2.2 ^2
  have gc:Continuous (fun q:K × T=>g q.1):=(continuousOn_iff_continuous_domRestrict.mp (cg.mono sub)).comp continuous_fst
  have bc:Continuous (fun q:K × T=>b q.1):=(continuousOn_iff_continuous_domRestrict.mp (cb.mono sub)).comp continuous_fst
  have cC:Continuous (fun q:K × T=>c q.1):=(continuousOn_iff_continuous_domRestrict.mp (cc.mono sub)).comp continuous_fst
  have gn (q:K×T):g q.1 ≠ 0:=(gp q.1 (sub q.1.property)).ne'
  have h1:Continuous (fun q:K×T=>q.2.1):=continuous_fst.comp continuous_snd
  have h2:Continuous (fun q:K×T=>q.2.2.1):=continuous_fst.comp (continuous_snd.comp continuous_snd)
  have h3:Continuous (fun q:K×T=>q.2.2.2):=continuous_snd.comp (continuous_snd.comp continuous_snd)
  have quot:Continuous (fun q:K×T=>((b q.1)^2+(c q.1)^2)/(g q.1)):=((bc.pow 2).add (cC.pow 2)).div gc gn
  have cont:Continuous G:=by
    dsimp only [G,normalGraphE,normalGraphF,normalGraphG]
    have first:=((gc.sub (((continuous_const (y:=(2:ℝ))).mul h1).mul bc)).add ((h1.pow 2).mul quot)).add (h2.pow 2)
    have second:=((gc.add (((continuous_const (y:=(2:ℝ))).mul h1).mul bc)).add ((h1.pow 2).mul quot)).add (h3.pow 2)
    have mixed:=(((continuous_const (y:=(-2:ℝ))).mul h1).mul cC).add (h2.mul h3)
    exact (first.mul second).sub (mixed.pow 2)
  have zero (w:K):0<G (w,(0:T)):=by
    simpa [G,T,normalGraphE,normalGraphF,normalGraphG] using mul_pos (gp w (sub w.property)) (gp w (sub w.property))
  let : CompactSpace K:=isCompact_iff_compactSpace.mp kc
  obtain ⟨U,V,_,vo,allIn,zeroIn,good⟩:=generalized_tube_lemma (isCompact_univ (X:=K))
    (isCompact_singleton (x:=(0:T))) (isOpen_lt continuous_const cont)
    (show (univ:Set K) ×ˢ ({0}:Set T) ⊆ {q|0<G q} by
      rintro ⟨w,t⟩ ⟨_,ht⟩
      obtain rfl:=mem_singleton_iff.mp ht
      exact zero w)
  obtain ⟨δ,dp,inside⟩:=Metric.mem_nhds_iff.mp (vo.mem_nhds (zeroIn (mem_singleton _)))
  refine ⟨δ,dp,?_⟩
  intro z hz u du sm
  have uu:|u z|<δ:=lt_of_le_of_lt (le_add_of_nonneg_right (norm_nonneg _)) sm
  have df:‖fderiv ℝ u z‖<δ:=lt_of_le_of_lt (le_add_of_nonneg_left (abs_nonneg _)) sm
  have derivBound (v:ℂ) (vv:‖v‖=1):|fderiv ℝ u z v|<δ:=by
    simpa [Real.norm_eq_abs,vv] using ((fderiv ℝ u z).le_opNorm v).trans_lt (show ‖fderiv ℝ u z‖ * ‖v‖ < δ by simpa [vv] using df)
  have near:(u z,fderiv ℝ u z 1,fderiv ℝ u z I)∈ball (0:T) δ:=by
    simpa [mem_ball,T,Prod.dist_eq,Real.dist_eq,max_lt_iff] using
      And.intro uu (And.intro (derivBound 1 norm_one) (derivBound I norm_I))
  rw [normal_graph_coordinateGram (localReg z (sub hz)) du]
  exact good (show ((⟨z,hz⟩:K),u z,fderiv ℝ u z 1,fderiv ℝ u z I) ∈ U ×ˢ V from
    ⟨allIn (mem_univ _),inside near⟩)

end TwoAxisHelicoid.Paper
