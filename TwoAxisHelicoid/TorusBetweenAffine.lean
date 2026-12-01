import TwoAxisHelicoid.TorusActualLifts
import TwoAxisHelicoid.PointedTorusUniformization

/-! Actual maps between two different complex tori have affine entire
lifts. The lattice increments, linearity, and multiplier equivalence are
derived from the given map, not supplied as marking premises. -/

noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Topology
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1400000

theorem entire_period_increments_affine (L : PeriodPair) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f)
    (inc : ∀ k∈L.lattice,∃ v : ℂ,∀ z,f (z+k)=f z+v) :
    ∃ c d : ℂ,∀ z,f z=c*z+d := by
  have per (z k : ℂ) (hk : k∈L.lattice) : deriv f (z+k)=deriv f z := by
    obtain ⟨v,hv⟩ := inc k hk
    have d₁:=(hf (z+k)).hasDerivAt.comp z ((hasDerivAt_id z).add_const k)
    have d₂:=(hf z).hasDerivAt.add_const v
    have eq : (fun z => f (z+k))=(fun z => f z+v) := funext hv
    simp only [Function.comp_def,id_eq,mul_one] at d₁
    rw [eq] at d₁
    exact d₁.unique d₂
  have diff : Differentiable ℂ (deriv f) := fun z => (hf.analyticAt z).deriv.differentiableAt
  let c:=deriv f 0
  have dc (z : ℂ) : deriv f z=c := entire_lattice_periodic_constant L diff per z 0
  obtain ⟨d,eq⟩ := isOpen_univ.exists_eq_add_of_deriv_eq
    (f:=f) (g:=fun z : ℂ => c*z) isPreconnected_univ hf.differentiableOn
    (differentiable_id.const_mul c).differentiableOn
    (fun z _ => by rw [deriv_const_mul_id];exact dc z)
  exact ⟨c,d,fun z => eq (mem_univ z)⟩

theorem torus_holomorphic_map_zero_linear {L M : PeriodPair}
    {f : PeriodTorus L → PeriodTorus M} (hf : TorusHolomorphic L M f) (zero : f 0=0) :
    ∃ c : ℂ,(∀ z,periodTorusProjection M (c*z)=f (periodTorusProjection L z)) ∧
      ∀ z∈L.lattice,c*z∈M.lattice := by
  obtain ⟨F,hF,F0,lift,inc⟩ := torus_holomorphic_map_has_entire_lift L M hf 0 0 (by change (0:PeriodTorus M)=f 0;exact zero.symm)
  obtain ⟨c,d,aff⟩ := entire_period_increments_affine L hF (fun k hk => by
    obtain ⟨v,_,hv⟩ := inc k hk;exact ⟨v,hv⟩)
  have d0 : d=0 := by simpa [F0] using (aff 0).symm
  have linear (z : ℂ) : F z=c*z := by simpa only [d0,add_zero] using aff z
  refine ⟨c,fun z => by rw [← linear z];exact lift z,?_⟩
  intro z hz
  apply (periodTorusProjection_eq_zero M _).mp
  rw [← linear z,lift,(periodTorusProjection_eq_zero L z).mpr hz,zero]

theorem torus_holomorphic_homeomorph_zero_linear {L M : PeriodPair}
    (f : PeriodTorus L ≃ₜ PeriodTorus M) (hf : TorusHolomorphic L M f) (zero : f 0=0) :
    ∃ c : ℂ,c≠0 ∧ (∀ z,periodTorusProjection M (c*z)=f (periodTorusProjection L z)) ∧
      ∀ z,z∈L.lattice ↔ c*z∈M.lattice := by
  obtain ⟨c,lift,mem⟩ := torus_holomorphic_map_zero_linear hf zero
  have iff (z : ℂ) : z∈L.lattice ↔ c*z∈M.lattice := by
    constructor
    · exact mem z
    · intro hz
      apply (periodTorusProjection_eq_zero L z).mp
      apply f.injective
      rw [zero,← lift]
      exact (periodTorusProjection_eq_zero M _).mpr hz
  refine ⟨c,?_,lift,iff⟩
  intro hc
  apply L.ω₁_div_two_notMem_lattice
  apply (iff _).mpr
  rw [hc,zero_mul]
  exact M.lattice.zero_mem

theorem torusHolomorphic_of_contMDiff {L M : PeriodPair}
    {f : PeriodTorus L → PeriodTorus M}
    (hf : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω f) : TorusHolomorphic L M f := by
  intro z
  let q:=f (periodTorusProjection L z)
  let e:=chartAt ℂ q
  let F:=e ∘ f ∘ periodTorusProjection L
  have src : q∈e.source := mem_chart_source ℂ q
  have d := (contMDiffAt_of_mem_maximalAtlas (I:=𝓘(ℂ,ℂ)) (n:=ω)
    (IsManifold.subset_maximalAtlas (chart_mem_atlas ℂ q)) src).comp z
    ((hf.comp (periodTorusProjection_contMDiff L)).contMDiffAt)
  refine ⟨F,d.contDiffAt.analyticAt,?_⟩
  have near := (hf.continuous.comp (periodTorusProjection_contMDiff L).continuous).continuousAt.eventually
    (e.open_source.mem_nhds src)
  filter_upwards [near] with w hw
  change periodTorusProjection M (e (f (periodTorusProjection L w)))=f (periodTorusProjection L w)
  rw [← periodTorus_chart_symm_eq_projection M q]
  exact e.left_inv hw

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.entire_period_increments_affine
#print axioms TwoAxisHelicoid.torus_holomorphic_homeomorph_zero_linear
#print axioms TwoAxisHelicoid.torusHolomorphic_of_contMDiff
