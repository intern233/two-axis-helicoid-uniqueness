import TwoAxisHelicoid.PaperTheSignedGaussImageOfEveryOpenPartOfAnEntirePointedNonflatMinimalPlaneDeterminesEveryRealAnalyticEquationOnTheWholeUnitSphere
import TwoAxisHelicoid.PaperAProperNonflatActualPointedMinimalPlaneHitsEveryTranslatedPlaneAndDoesSoUniformlyInDirectionOnBoundedParameterDisks
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace

/-- Fix any height and positive thickness. The same finite parameter window and positive
normal-component bound work for all choices of height direction and all choices of test
direction, including arbitrarily high positive or negative prescribed heights. -/
theorem CenteredOriginalPlaneCharts.uniform_signed_gauss_transversality_in_every_prescribed_open_affine_height_slab
    {s:PaperSurface}{q:ℕ→s.carrier}{b:ℕ→ℝ}{l:Ultrafilter ℕ}{F:ℂ→E3}
    (A:CenteredOriginalPlaneCharts s q b l F)(proper:IsProperMap F)(base:F 0=0)
    (side:∀n:E3,‖n‖=1→∀r>0,∃u:ℂ,‖F u‖<r ∧ 0 < inner ℝ (F u) n)
    {ν:E3→E3}(field:IsGeometricUnitNormalField (range F) ν)
    (dense:∀m:E3,‖m‖=1→∀ε>0,∃x∈range F,dist (ν x) m<ε)
    (H:ℝ){ε:ℝ}(ep:0<ε):
    ∃K>0,∃η>0,∀n:E3,‖n‖=1→∀m:E3,‖m‖=1→∃w:ℂ,‖w‖<K ∧ |inner ℝ (F w) n-H|<ε ∧ η < |inner ℝ (ν (F w)) m|:=by
  classical
  let S:=(sphere (0:E3) 1) ×ˢ (sphere (0:E3) 1)
  have hit(t:S):∃w:ℂ,|inner ℝ (F w) t.val.1-H|<ε ∧ 0 < |inner ℝ (ν (F w)) t.val.2|:=by
    let U:={w:ℂ| |inner ℝ (F w) t.val.1-H|<ε}
    have op:IsOpen U:=isOpen_lt ((proper.continuous.inner continuous_const).sub continuous_const).abs continuous_const
    have n:=mem_sphere_zero_iff_norm.mp t.property.1
    obtain ⟨z,eq⟩:=(A.surjective_heights_and_uniform_directional_excursions proper base side).1 _ n H
    have nonempty:U.Nonempty:=⟨z,by change |inner ℝ (F z) t.val.1-H|<ε;simpa only [eq,sub_self,abs_zero] using ep⟩
    obtain ⟨w,hw,normal⟩:=A.every_open_nonempty_window_has_a_normal_with_nonzero_component_in_any_direction field dense op nonempty t.val.2 (mem_sphere_zero_iff_norm.mp t.property.2)
    exact ⟨w,hw,normal⟩
  choose w high pos using hit
  let d:=fun t:S=>|inner ℝ (ν (F (w t))) t.val.2|/2
  have dp(t:S):0<d t:=half_pos (pos t)
  let V:=fun t:S=>{p:E3×E3| |inner ℝ (F (w t)) p.1-H|<ε ∧ d t < |inner ℝ (ν (F (w t))) p.2|}
  have vo(t:S):IsOpen (V t):=by
    change IsOpen ({p:E3×E3| |inner ℝ (F (w t)) p.1-H|<ε} ∩ {p:E3×E3|d t < |inner ℝ (ν (F (w t))) p.2|})
    apply IsOpen.inter
    · exact isOpen_lt (by fun_prop) continuous_const
    · exact isOpen_lt continuous_const (by fun_prop)
  have cover:S⊆⋃t:S,V t:=by
    intro k hk
    let t:S:=⟨k,hk⟩
    exact mem_iUnion.mpr ⟨t,high t,half_lt_self (pos t)⟩
  obtain ⟨P,cov⟩:=((isCompact_sphere (0:E3) 1).prod (isCompact_sphere (0:E3) 1)).elim_finite_subcover V vo cover
  choose k big using fun t:S=>exists_nat_gt (max ‖w t‖ (1/d t))
  let K:ℝ:=(P.sup k:ℕ)+1
  have kp:0<K:=by dsimp only [K];positivity
  refine ⟨K,kp,1/K,one_div_pos.mpr kp,?_⟩
  intro n un m um
  obtain ⟨t,used,h⟩:=mem_iUnion₂.mp (cov (show (n,m)∈S from ⟨mem_sphere_zero_iff_norm.mpr un,mem_sphere_zero_iff_norm.mpr um⟩))
  have ik:(k t:ℝ)≤(P.sup k:ℕ):=by exact_mod_cast (show k t≤P.sup k from Finset.le_sup used)
  have lk:(k t:ℝ)<K:=by dsimp only [K];linarith only [ik]
  have bound:1/d t<K:=((le_max_right _ _).trans_lt (big t)).trans lk
  have low:1/K<d t:=by
    apply (div_lt_iff₀ kp).mpr
    rw [mul_comm];exact (div_lt_iff₀ (dp t)).mp bound
  exact ⟨w t,((le_max_left _ _).trans_lt (big t)).trans lk,h.1,low.trans h.2⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.CenteredOriginalPlaneCharts.uniform_signed_gauss_transversality_in_every_prescribed_open_affine_height_slab
