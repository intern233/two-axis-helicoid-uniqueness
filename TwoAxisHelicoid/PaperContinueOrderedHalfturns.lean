import TwoAxisHelicoid.PaperOrderedHalfturnLifts
import Mathlib.Topology.Order.MonotoneConvergence

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Topology Metric Manifold InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- For a leaf closed in its open halfspace, two disjoint half-turn images
exclude a positive limiting height of nested alternating fibers. -/
theorem alternating_disjoint_fiber_heights_tend_to_zero {Λ:Set E3} {m p:E3}
    (unit:‖m‖=1) (base:inner ℝ p m=0) (fixed:halfTurnY_E3 m=m)
    (disj:Disjoint Λ (halfTurnY_E3 '' Λ))
    (closed:∀ y∈closure Λ,0 < inner ℝ y m → y∈Λ)
    (z:ℕ→ℝ) (positive:∀ n,0<z n) (anti:Antitone z)
    (even:∀ n,p+z (2*n) • m∈Λ) (odd:∀ n,halfTurnY_E3 p+z (2*n+1) • m∈Λ) :
    Tendsto z atTop (𝓝 0) := by
  let a:=⨅ n,z n
  have lim:Tendsto z atTop (𝓝 a):=tendsto_atTop_ciInf anti ⟨0,by rintro _ ⟨n,rfl⟩;exact (positive n).le⟩
  have na:0≤a:=ge_of_tendsto' lim (fun n=>(positive n).le)
  have evenTop:Tendsto (fun n:ℕ=>2*n) atTop atTop:=tendsto_atTop_mono (fun n=>by change n≤2*n;omega) tendsto_id
  have oddTop:Tendsto (fun n:ℕ=>2*n+1) atTop atTop:=tendsto_atTop_mono (fun n=>by change n≤2*n+1;omega) tendsto_id
  have lc:p+a • m∈closure Λ:=mem_closure_of_tendsto
    (tendsto_const_nhds.add ((lim.comp evenTop).smul (tendsto_const_nhds (x:=m)))) (Eventually.of_forall even)
  have rc:halfTurnY_E3 p+a • m∈closure Λ:=mem_closure_of_tendsto
    (tendsto_const_nhds.add ((lim.comp oddTop).smul (tendsto_const_nhds (x:=m)))) (Eventually.of_forall odd)
  have zero:a=0:=by
    by_contra nz
    have pos:=lt_of_le_of_ne na (Ne.symm nz)
    have b:inner ℝ (p+a • m) m=a:=by rw [inner_add_left,base,real_inner_smul_left,real_inner_self_eq_norm_sq,unit];ring
    have moved:halfTurnY_E3 (p+a • m)=halfTurnY_E3 p+a • m:=by rw [map_add,map_smul,fixed]
    have b':inner ℝ (halfTurnY_E3 p+a • m) m=a:=by
      calc
        _=inner ℝ (halfTurnY_E3 (p+a • m)) (halfTurnY_E3 m):=by rw [moved,fixed]
        _=inner ℝ (p+a • m) m:=halfTurnY_E3.inner_map_map _ _
        _=a:=b
    exact Set.disjoint_left.mp disj (closed _ rc (by rw [b'];exact pos)) ⟨_,closed _ lc (by rw [b];exact pos),moved⟩
  rwa [zero] at lim

/-- Given a decreasing first lift and prescribed low-start lifts at each
step, disjointness forces every subsequent half-turn to decrease too. -/
theorem continue_decreasing_halfturn_lifts {Λ:Set E3} {m:E3}
    (fixed:halfTurnY_E3 m=m) (disj:Disjoint Λ (halfTurnY_E3 '' Λ))
    (B:ℕ→C(unitInterval,E3)) (turn:∀ n t,B (n+1) t=halfTurnY_E3 (B n t))
    (seam:∀ n,B (n+1) 0=B n 1) {δ C:ℝ}
    (lift:∀ n u,0<u → u<δ → B n 0+u • m∈Λ →
      ∃ f:C(unitInterval,ℝ),f 0=u ∧ ∀ t,0<f t ∧ f t≤C*u ∧ B n t+f t • m∈Λ)
    (seed:C(unitInterval,ℝ)) (low:seed 0<δ) (decr:seed 1<seed 0)
    (valid:∀ t,0<seed t ∧ seed t≤C*seed 0 ∧ B 0 t+seed t • m∈Λ) :
    ∃ F:ℕ→C(unitInterval,ℝ), F 0=seed ∧ (∀ n,F (n+1) 0=F n 1) ∧
      StrictAnti (fun n=>F n 0) ∧ ∀ n t,0<F n t ∧ F n t≤C*F n 0 ∧ B n t+F n t • m∈Λ := by
  let D(n:ℕ):={f:C(unitInterval,ℝ) // f 0<δ ∧ f 1<f 0 ∧
    ∀ t,0<f t ∧ f t≤C*f 0 ∧ B n t+f t • m∈Λ}
  let initial:D 0:=⟨seed,low,decr,valid⟩
  have next(n:ℕ)(v:D n):∃ w:D (n+1),w.val 0=v.val 1:=by
    have lp:0<v.val 1:=(v.property.2.2 1).1
    have lδ:v.val 1<δ:=v.property.2.1.trans v.property.1
    have lm:B (n+1) 0+v.val 1 • m∈Λ:=by rw [seam];exact (v.property.2.2 1).2.2
    obtain ⟨g,g0,good⟩:=lift (n+1) _ lp lδ lm
    have neq(t:unitInterval):g t≠v.val t:=by
      intro eq
      apply Set.disjoint_left.mp disj (good t).2.2
      refine ⟨_,(v.property.2.2 t).2.2,?_⟩
      rw [map_add,map_smul,fixed,eq,turn]
    have endlt:g 1<v.val 1:=by
      by_contra! back
      have at0:g 0≤v.val 0:=g0 ▸ v.property.2.1.le
      obtain ⟨w,eq⟩:=intermediate_value_univ₂ g.continuous v.val.continuous at0 back
      exact neq w eq
    refine ⟨⟨g,g0 ▸ lδ,g0 ▸ endlt,?_⟩,g0⟩
    exact fun t=>by rw [g0];exact good t
  choose step agree using next
  let b:(n:ℕ)→D n:=fun n=>Nat.rec initial step n
  have matchAt(n:ℕ):(b (n+1)).val 0=(b n).val 1:=agree n (b n)
  refine ⟨fun n=>(b n).val,rfl,matchAt,strictAnti_nat_of_succ_lt (fun n=>?_),fun n=>(b n).property.2.2⟩
  change (b (n+1)).val 0<(b n).val 0
  rw [matchAt]
  exact (b n).property.2.1
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.alternating_disjoint_fiber_heights_tend_to_zero
#print axioms TwoAxisHelicoid.Paper.continue_decreasing_halfturn_lifts
