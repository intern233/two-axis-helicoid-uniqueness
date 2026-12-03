import TwoAxisHelicoid.DiskMobiusDistance
import TwoAxisHelicoid.HarmonicImmersionReparametrization
import TwoAxisHelicoid.MaximalHarmonicImmersionChart

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Metric Complex Filter Function Topology Manifold
open scoped Topology ContDiff Manifold ComplexConjugate

/-- A full plane or disk parameter can send any prescribed interior point to the origin while keeping exactly the same parameter domain. -/
theorem full_domain_centering_biholomorphism {Ω:Set ℂ} (canonical:Ω=univ ∨ Ω=ball 0 1)
    {p:ℂ} (hp:p∈Ω):∃ c:OpenPartialHomeomorph ℂ ℂ,c.source=Ω ∧ c.target=Ω ∧ c p=0 ∧
    (∀ z∈c.source,AnalyticAt ℂ c z) ∧ (∀ z∈c.target,AnalyticAt ℂ c.symm z) := by
  rcases canonical with rfl|rfl
  · let e:OpenPartialHomeomorph ℂ ℂ:={
      toFun:=fun z=>z-p,invFun:=fun z=>z+p,source:=univ,target:=univ,
      map_source':=fun _ _=>mem_univ _,map_target':=fun _ _=>mem_univ _,
      left_inv':=fun z _=>sub_add_cancel z p,right_inv':=fun z _=>by simp,
      open_source:=isOpen_univ,open_target:=isOpen_univ,
      continuousOn_toFun:=(continuous_id.sub continuous_const).continuousOn,
      continuousOn_invFun:=(continuous_id.add continuous_const).continuousOn }
    exact ⟨e,rfl,rfl,sub_self p,fun _ _=>analyticAt_id.sub analyticAt_const,fun _ _=>analyticAt_id.add analyticAt_const⟩
  · have hneg:=diskMobius_neg_mem hp
    let e:OpenPartialHomeomorph ℂ ℂ:={
      toFun:=diskMobius p,invFun:=diskMobius (-p),source:=complexUnitDisk,target:=complexUnitDisk,
      map_source':=fun _ hz=>diskMobius_mapsTo hp hz,map_target':=fun _ hz=>diskMobius_mapsTo hneg hz,
      left_inv':=fun _ hz=>diskMobius_inverse hp hz,right_inv':=fun _ hz=>by simpa only [neg_neg] using diskMobius_inverse hneg hz,
      open_source:=isOpen_ball,open_target:=isOpen_ball,
      continuousOn_toFun:=fun _ hz=>(diskMobius_analyticAt hp hz).continuousAt.continuousWithinAt,
      continuousOn_invFun:=fun _ hz=>(diskMobius_analyticAt hneg hz).continuousAt.continuousWithinAt }
    exact ⟨e,rfl,rfl,by change diskMobius p p=0;simp [diskMobius],fun _ hz=>diskMobius_analyticAt hp hz,fun _ hz=>diskMobius_analyticAt hneg hz⟩

/-- Recenter the actual uniformizing harmonic immersion chart itself. Its preferred real smooth structure, harmonicity, metric conformality and rank are preserved. -/
theorem recenter_actual_full_harmonic_chart {M:Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y:M→Fin 3→ℝ} (e:OpenPartialHomeomorph M ℂ)
    (src:e.source=univ) (tar:e.target=univ ∨ e.target=ball 0 1)
    (atlas:e∈IsManifold.maximalAtlas 𝓘(ℝ,ℂ) ∞ M) (geom:HarmonicImmersionChart Y e) (p:M):
    ∃ d:OpenPartialHomeomorph M ℂ,d.source=univ ∧ d.target=e.target ∧ d p=0 ∧
      d∈IsManifold.maximalAtlas 𝓘(ℝ,ℂ) ∞ M ∧ HarmonicImmersionChart Y d := by
  have ps:p∈e.source:=src ▸ mem_univ _
  obtain ⟨c,csrc,ctar,zero,hol,invHol⟩:=full_domain_centering_biholomorphism tar (e.map_source ps)
  let d:=e.trans c
  have ds:d.source=univ:=by
    apply eq_univ_of_forall
    intro j
    have js:j∈e.source:=src ▸ mem_univ _
    exact ⟨js,csrc ▸ e.map_source js⟩
  have dt:d.target=e.target:=by
    ext j
    constructor
    · intro hj
      exact ctar ▸ hj.1
    · intro hj
      have jt:j∈c.target:=ctar ▸ hj
      exact ⟨jt,csrc ▸ c.map_target jt⟩
  have forward:ContMDiffOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ c c.source:=fun z hz=>
    ((hol z hz).contDiffAt.restrict_scalars ℝ).contMDiffAt.contMDiffWithinAt
  have backward:ContMDiffOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ c.symm c.target:=fun z hz=>
    ((invHol z hz).contDiffAt.restrict_scalars ℝ).contMDiffAt.contMDiffWithinAt
  have da:d∈IsManifold.maximalAtlas 𝓘(ℝ,ℂ) ∞ M:=d.mem_maximalAtlas_of_contMDiffOn
    (forward.comp (contMDiffOn_of_mem_maximalAtlas atlas |>.mono inter_subset_left) (fun z hz=>hz.2))
    ((contMDiffOn_symm_of_mem_maximalAtlas atlas).comp (backward.mono inter_subset_left) (fun z hz=>hz.2))
  refine ⟨d,ds,dt,zero,da,?_⟩
  intro z hz
  have zc:z∈c.target:=hz.1
  have ce:c.symm z∈e.target:=hz.2
  have germ:c ∘ c.symm=ᶠ[𝓝 z] id:=Filter.eventually_of_mem (c.open_target.mem_nhds zc) (fun w hw=>c.right_inv hw)
  have prod:deriv c (c.symm z)*deriv c.symm z=1:=
    (deriv_comp z (hol _ (c.map_target zc)).differentiableAt (invHol z zc).differentiableAt).symm.trans
    (germ.deriv_eq.trans (deriv_id z))
  have non:deriv c.symm z≠0:=fun eq=>by rw [eq,mul_zero] at prod;exact zero_ne_one prod
  exact harmonic_immersion_reparametrization (geom _ ce).1 (geom _ ce).2.1 (geom _ ce).2.2 (invHol z zc) non

end TwoAxisHelicoid.Paper
