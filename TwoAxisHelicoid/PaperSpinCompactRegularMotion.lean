import TwoAxisHelicoid.PaperSpinLevelShiftDerivative
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology
open scoped Topology ContDiff Manifold SmoothPlanarSpin
local notation "Rplane" => 𝓘(ℝ,ℂ)
variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

/-- A jointly smooth physical displacement through the identity with
strictly increasing height everywhere on a prescribed compact regular
region. Its finite chart construction uses no assumed global flow. -/
theorem spin_compact_regular_height_motion {f : Y→ℝ} (sf : ContMDiff Rplane 𝓘(ℝ) ∞ f)
    {K:Set Y} (ck : IsCompact K) (reg : ∀ y∈K,spinSurfaceRegularAt f y) :
    ∃ (F:Y × ℝ→Y) (d:Y→ℝ), (∀y,F (y,0)=y) ∧ spinLevelMotionSmooth F ∧
      (∀y,HasDerivAt (fun t=>f (F (y,t))) (d y) 0) ∧ (∀y,0≤d y) ∧ ∀y∈K,0<d y := by
  classical
  have chooseOne (p:K) : ∃ (a:Y) (v:ℂ) (b:SmoothBumpFunction Rplane (p:Y)),
      tsupport b⊆(chartAt ℂ a).source ∧
      ∀ y∈tsupport b,0<fderiv ℝ (f ∘ (chartAt ℂ a).symm) (chartAt ℂ a y) v := by
    obtain ⟨a,ys,nz⟩ := reg p p.2
    let c:=chartAt ℂ a
    let u:=f ∘ c.symm
    let A:=fderiv ℝ u (c p)
    obtain ⟨v,pos⟩ : ∃ v:ℂ,0<A v := by
      by_contra! bad
      exact nz (ContinuousLinearMap.ext (fun v=>by
        have n := bad (-v)
        rw [map_neg] at n
        exact le_antisymm (bad v) (neg_nonpos.mp n)))
    have su : ContDiffAt ℝ ∞ u (c p) := (sf.contMDiffAt.comp (c p) (smoothSurfaceChartInverse_at a (c.map_source ys))).contDiffAt
    have cont : ContinuousAt (fun y:Y=>fderiv ℝ u (c y) v) p :=
      ((su.fderiv_right (m:=0) (by simp)).continuousAt.clm_apply continuousAt_const).comp (c.continuousAt ys)
    obtain ⟨b,_,sub⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I:=Rplane) (p:Y)).mem_iff.mp
      (inter_mem (c.open_source.mem_nhds ys) (cont (Ioi_mem_nhds pos)))
    exact ⟨a,v,b,fun y hy=>(sub hy).1,fun y hy=>(sub hy).2⟩
  choose a v b src pos using chooseOne
  let U (p:K) := {y:Y | 0<b p y}
  obtain ⟨S,cover⟩ := ck.elim_finite_subcover U (fun p=>isOpen_lt continuous_const (b p).continuous)
    (fun y hy=>mem_iUnion.mpr ⟨⟨y,hy⟩,show 0<b ⟨y,hy⟩ y by rw [(b ⟨y,hy⟩).eq_one];norm_num⟩)
  have make (T:Finset K) : ∃ (F:Y × ℝ→Y) (d:Y→ℝ),(∀y,F (y,0)=y) ∧ spinLevelMotionSmooth F ∧
      (∀y,HasDerivAt (fun t=>f (F (y,t))) (d y) 0) ∧ (∀y,0≤d y) ∧ ∀ i∈T,∀y∈U i,0<d y := by
    induction T using Finset.induction_on with
    | empty => exact ⟨Prod.fst,0,fun _=>rfl,fun _=>Eventually.of_forall (fun _=>contMDiffAt_fst),
          fun y=>hasDerivAt_const 0 (f y),fun _=>le_rfl,by simp⟩
    | @insert i T _ ih =>
      obtain ⟨F,d,base,sF,old,d0,good⟩ := ih
      let c:=chartAt ℂ (a i)
      let h (y:Y) := b i y*fderiv ℝ (f ∘ c.symm) (c y) (v i)
      have hp (y:Y) (hy:y∈U i) : 0<h y := mul_pos hy (pos i y (subset_tsupport (b i) (ne_of_gt hy)))
      have hn (y:Y) : 0≤h y := by
        by_cases z : b i y=0
        · simp [h,z]
        · exact (hp y (lt_of_le_of_ne (b i).nonneg (Ne.symm z))).le
      obtain ⟨zero,sm⟩ := spin_level_chart_shift_smooth base sF (a i) (b i).contMDiff (v i) (src i)
      refine ⟨_,fun y=>d y+h y,zero,sm,fun y=>spin_level_chart_shift_derivative base sF sf (a i) (v i) (src i) y (old y),
        fun y=>add_nonneg (d0 y) (hn y),?_⟩
      intro j hj y hy
      rcases Finset.mem_insert.mp hj with rfl|mem
      · exact add_pos_of_nonneg_of_pos (d0 _) (hp y hy)
      · exact add_pos_of_pos_of_nonneg (good _ mem _ hy) (hn y)
  obtain ⟨F,d,bF,sF,hD,nD,pD⟩ := make S
  refine ⟨F,d,bF,sF,hD,nD,?_⟩
  intro y hy
  obtain ⟨i,mem,hit⟩ := mem_iUnion₂.mp (cover hy)
  exact pD i mem y hit
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_compact_regular_height_motion
