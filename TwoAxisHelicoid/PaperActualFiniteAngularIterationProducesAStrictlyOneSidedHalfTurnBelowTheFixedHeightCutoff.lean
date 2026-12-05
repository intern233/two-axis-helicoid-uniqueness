import TwoAxisHelicoid.PaperEveryBoundedTransverseHeightIntervalOverAFixedTrueProjectedPointContainsFinitelyManyMaterialPoints
import TwoAxisHelicoid.PaperMonotoneTrueHalfTurnReturnsEscapeEveryFiniteCentralPhysicalFiber
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace Matrix
open scoped Topology RealInnerProductSpace unitInterval

/-- Iterate on one fixed physical circle. The finite list retains
the actual half-turn paths and their genuine reflected endpoint
identities. Its last entire semicircle is strongly on one side of
zero, while every path stays within half the radius in axial height. -/
theorem actual_finite_half_turn_returns_produce_one_strictly_signed_semicircle_at_the_same_radius
    (s:PaperSurface)(N:s.carrier→E3)(nc:Continuous N)(unit:∀q,‖N q‖=1)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    {m:E3}(mu:‖m‖=1)(β:C(unitInterval,E3))(r:ℝ)(rp:0<r)(f:s.carrier≃ₜs.carrier)(o:s.carrier):
    let X:=coordinateToEuclidean ∘ s.position
    let Q:=fun q=>fixedNormalProjection m (X q)
    let H:=fun q=>inner ℝ m (X q)
    Q o=r • β 0 → H o=0 →
    (∀q,Q q=r • β 1→Q (f q)=r • β 0) → (∀q,H (f q)=H q) →
    (∀q,Q q=r • β 0→|H q|≤r/2→inner ℝ m (N q)≠0) →
    (∀q,Q q=r • β 0→|H q|≤r/2→∃g:C(unitInterval,s.carrier),g 0=q ∧ ∀t:unitInterval,
      Q (g t)=r • β t ∧ |H (g t)-H q|≤r/32 ∧ inner ℝ m (N (g t))≠0) →
    (∀g:C(unitInterval,s.carrier),g 0=o→(∀t:unitInterval,Q (g t)=r • β t)→H (g 1)≠0) →
    ∃n:ℕ,∃g:Fin (n+1)→C(unitInterval,s.carrier),
      g 0 0=o ∧ (∀j:Fin n,g j.succ 0=f (g j.castSucc 1)) ∧
      (∀j t,Q (g j t)=r • β t ∧ |H (g j t)|≤r/2 ∧ inner ℝ m (N (g j t))≠0) ∧
      ((∀t:unitInterval,r/8<H (g (Fin.last n) t)) ∨ (∀t:unitInterval,H (g (Fin.last n) t)< -(r/8))):=by
  classical
  intro X Q H start zero ret fh reg lift first
  let U: Set s.carrier:={q|Q q=r • β 0}
  let K:Set U:={p| |H p.1|≤r/2}
  have finite:K.Finite:=by
    have fin:=a_bounded_transverse_height_interval_contains_only_finitely_many_original_material_points s N nc unit orth mu (r • β 0) (r/2) (fun q h=>reg q h.1 h.2)
    apply (fin.preimage Subtype.val_injective.injOn).subset
    intro p hp
    exact ⟨p.2,hp⟩
  let g (p:U):C(unitInterval,s.carrier):=if h:p∈K then Classical.choose (lift p p.2 h) else ContinuousMap.const _ p.1
  have good(p:U)(h:p∈K):g p 0=p ∧ ∀t:unitInterval,Q (g p t)=r • β t ∧ |H (g p t)-H p.1|≤r/32 ∧ inner ℝ m (N (g p t))≠0:=by
    dsimp only [g];rw [dite_eq_left h];exact Classical.choose_spec (lift p p.2 h)
  let T (p:U):U:=if h:p∈K then ⟨f (g p 1),ret _ ((good p h).2 1).1⟩ else p
  have Tv(p:U)(h:p∈K):(T p).1=f (g p 1):=by dsimp only [T];rw [dite_eq_left h]
  let ho:=fun p:U=>H p.1
  let o':U:=⟨o,start⟩
  have ok:o'∈K:=by change |H o|≤r/2;rw [zero,abs_zero];positivity
  have move:ho (T o')≠ho o':=by change H (T o').1≠H o;rw [Tv _ ok,fh,zero];exact first _ (good _ ok).1 (fun t=>((good _ ok).2 t).1)
  have inc(p:U)(pk:p∈K)(q:U)(qk:q∈K)(lt:ho p<ho q):ho (T p)<ho (T q):=by
    change H (T p).1<H (T q).1
    rw [Tv _ pk,Tv _ qk,fh,fh]
    apply two_original_lifts_of_the_same_physical_path_preserve_their_initial_strict_height_order s N nc unit orth mu (g p) (g q) (fun t=>((good p pk).2 t).2.2) (fun t=>((good p pk).2 t).1.trans ((good q qk).2 t).1.symm) _ 1
    rw [(good p pk).1,(good q qk).1];exact lt
  obtain ⟨n,big,bounded,before⟩:=monotone_returns_from_a_zero_height_seed_escape_a_finite_central_physical_fiber ho T o' K finite
    (a:=r/4) (e:=r/32) (by positivity) (by positivity) zero (fun p hp=>show |ho p|≤r/2 by linarith only [hp,rp])
    (fun p h=>by change |H (T p).1-H p.1|≤_;rw [Tv _ h,fh];exact ((good p h).2 1).2.1) move inc
  let q:=fun k:ℕ=>T^[k] o'
  have mag(k:ℕ)(kn:k≤n):|ho (q k)|≤r/4+r/32:=by
    obtain ke|ke:=lt_or_eq_of_le kn
    · have a:=before k ke;change |ho (q k)|≤_ at a;linarith only [a,rp]
    · exact ke ▸ bounded
  have member(k:ℕ)(kn:k≤n):q k∈K:=by change |ho (q k)|≤r/2;linarith only [mag k kn,rp]
  let paths:=fun j:Fin (n+1)=>g (q j.val)
  refine ⟨n,paths,(good _ ok).1,?_,?_,?_⟩
  · intro j
    change g (q (j.val+1)) 0=f (g (q j.val) 1)
    rw [(good _ (member _ j.isLt)).1]
    exact (congrArg Subtype.val (Function.iterate_succ_apply' T j.val o')).trans (Tv _ (member _ j.isLt.le))
  · intro j t
    have a:=((good _ (member _ (Nat.le_of_lt_succ j.isLt))).2 t)
    refine ⟨a.1,?_,a.2.2⟩
    have z:|H (g (q j.val) t)|≤|H (g (q j.val) t)-ho (q j.val)|+|ho (q j.val)|:=by simpa only [sub_add_cancel] using abs_add_le (H (g (q j.val) t)-ho (q j.val)) (ho (q j.val))
    change |H (g (q j.val) t)|≤_
    linarith only [z,a.2.1,mag j.val (Nat.le_of_lt_succ j.isLt),rp]
  · change r/4< |ho (q n)| at big
    rcases lt_abs.mp big with pos|neg
    · left
      intro t
      have e:|H (g (q n) t)-ho (q n)|≤r/32:=((good _ (member n le_rfl)).2 t).2.1
      change r/8<H (g (q n) t)
      linarith only [pos,(abs_le.mp e).1,rp]
    · right
      intro t
      have e:|H (g (q n) t)-ho (q n)|≤r/32:=((good _ (member n le_rfl)).2 t).2.1
      change H (g (q n) t)< -(r/8)
      linarith only [neg,(abs_le.mp e).2,rp]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.actual_finite_half_turn_returns_produce_one_strictly_signed_semicircle_at_the_same_radius

