import TwoAxisHelicoid.PaperActualOriginalHighHeightArms
import TwoAxisHelicoid.PaperSingleAffineFiberDetectsPoleDegree
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex Bornology
open scoped Topology ContDiff Manifold

/-- A single connected regular high level suffices to read the order of any
meromorphic complex height on the original surface. Positivity of the pole
order follows from the actual surjectivity of the spatial height. -/
theorem PaperSurface.height_double_pole_from_one_connected_generic_level
    (s:PaperSurface) (F:HelicoidSpatialFrame) :
    let H := fun q => F.homeo (s.position q) 2
    ∃ W:s.carrier→ℂ, (∀q,(W q).re=H q) ∧ ∃ B:Set ℝ, B.Countable ∧ ∃ d:ℝ,
      (∀ c:ℝ,d < |c| → c∉B → Nonempty (BBHorizontalLevelArms s.carrier W c)) ∧
      ∀ c:ℝ,d < |c| → c∉B → IsPreconnected (H ⁻¹' {c}) →
        ∀ E:PuncturedComplexEnd s.carrier,
          let G:=W ∘ E.coord.symm
          MeromorphicAt G 0 → meromorphicOrderAt G 0 = ((-1:ℤ):WithTop ℤ) ∧
            MeromorphicAt (deriv G) 0 ∧ meromorphicOrderAt (deriv G) 0 = ((-2:ℤ):WithTop ℤ) := by
  intro H
  obtain ⟨W,realPart,B,count,d,all⟩ := s.generic_high_actual_levels_supply_BB_arms F
  refine ⟨W,realPart,B,count,d,fun c h cb=>(all c h cb).1,?_⟩
  intro c big cb conn E G mer
  let Z := H ⁻¹' {c}
  have _ : PreconnectedSpace Z := isPreconnected_iff_preconnectedSpace.mp conn
  have ch : Continuous H := (continuous_apply 2).comp (F.homeo.continuous.comp s.closedEmbedding.continuous)
  have inj : InjOn W {x:s.carrier | x∈univ ∧ (W x).re=c} := by
    intro x hx y hy eq
    let p:Z := ⟨x,(realPart x).symm.trans hx.2⟩
    let q:Z := ⟨y,(realPart y).symm.trans hy.2⟩
    have whole : connectedComponent p = univ := by rw [←connectedComponentIn_univ]; exact isPreconnected_univ.connectedComponentIn (mem_univ p)
    have qc : q∈connectedComponent p := whole ▸ mem_univ _
    let p' : connectedComponent p := ⟨p,mem_connectedComponent⟩
    let q' : connectedComponent p := ⟨q,qc⟩
    have co := ((all c big cb).2 p).1
    have same : p'=q' := co.injective (congrArg Complex.im eq)
    exact congrArg (fun t:connectedComponent p=>t.val.val) same
  have neg : meromorphicOrderAt G 0 < 0 := by
    by_contra! ge
    obtain ⟨z,tends⟩ := (tendsto_nhds_iff_meromorphicOrderAt_nonneg mer).mpr ge
    have up : ∀ᶠ w in 𝓝[≠] (0:ℂ),(G w).re < z.re+1 :=
      (continuous_re.continuousAt.tendsto.comp tends).eventually (gt_mem_nhds (lt_add_one z.re))
    have src : E.coord.source∈cocompact s.carrier := by simpa only [compl_compl] using E.compact_core.compl_mem_cocompact
    have bound : ∀ᶠ x in cocompact s.carrier,H x<z.re+1 := by
      filter_upwards [src,E.to_punctured_zero.eventually up] with x hx less
      simpa only [G,comp_apply,E.coord.left_inv hx,realPart] using less
    obtain ⟨K,ck,out⟩ := mem_cocompact.mp bound
    obtain ⟨D,bd⟩ := ck.exists_bound_of_continuousOn ch.continuousOn
    obtain ⟨p,high⟩ := s.frame_height_surjective F (max D (z.re+1)+1)
    change H p = _ at high
    have dominates : D < H p := high ▸ lt_of_le_of_lt (le_max_left ..) (lt_add_one _)
    have pk : p∉K := fun hit => dominates.not_ge ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using bd p hit))
    exact (lt_of_lt_of_le (out pk) (le_of_lt (high ▸ lt_of_le_of_lt (le_max_right ..) (lt_add_one _)))).false
  obtain ⟨m,hm⟩ := WithTop.ne_top_iff_exists.mp neg.ne_top
  have mn : m<0 := WithTop.coe_lt_coe.mp (by rw [hm,WithTop.coe_zero];exact neg)
  have simple : meromorphicOrderAt G 0=((-1:ℤ):WithTop ℤ) := by
    cases m with
    | ofNat j => exact ((Int.natCast_nonneg j).not_gt mn).elim
    | negSucc j =>
      have order : meromorphicOrderAt G 0=((-(j.succ:ℤ):ℤ):WithTop ℤ) := hm.symm
      have one := complex_height_pole_degree_one_from_one_injective_level E (n:=j.succ) (Nat.succ_pos j) mer order univ_mem c inj
      have eq : j=0 := Nat.succ.inj one
      subst j
      exact hm.symm
  exact ⟨simple,mer.deriv,meromorphicOrderAt_deriv_eq_sub_one (𝕜:=ℂ) (n:=(-1:ℤ)) (by norm_num) simple⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.PaperSurface.height_double_pole_from_one_connected_generic_level
