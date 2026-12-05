import TwoAxisHelicoid.PaperEveryBoundedTransverseHeightIntervalOverAFixedTrueProjectedPointContainsFinitelyManyMaterialPoints
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace Matrix
open scoped Topology RealInnerProductSpace unitInterval

/-- For an actual compatible finite half-turn chain, the first strict
edge comparison propagates throughout all later edges and all pairs of
neighboring arcs. In particular the terminal two boundary points of
a noninitial semicircle cannot equal the original zero-height seed. -/
theorem all_edges_in_a_true_material_half_turn_chain_keep_the_order_of_its_first_return
    (s:PaperSurface)(N:s.carrier→E3)(nc:Continuous N)(unit:∀q,‖N q‖=1)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    {m:E3}(mu:‖m‖=1){n:ℕ}(g:Fin (n+1)→C(unitInterval,s.carrier)):
    let X:=coordinateToEuclidean ∘ s.position
    let H:=fun q=>inner ℝ m (X q)
    (∀j t,inner ℝ m (N (g j t))≠0)→
    (∀i j t,fixedNormalProjection m (X (g i t))=fixedNormalProjection m (X (g j t)))→
    (∀i:Fin n,H (g i.succ 0)=H (g i.castSucc 1))→H (g 0 0)=0→H (g 0 1)≠0→
    ((∀j,0<H (g j 1)) ∧ (∀j,j≠0→0<H (g j 0)) ∧ (∀j:Fin n,∀t,H (g j.castSucc t)<H (g j.succ t))) ∨
    ((∀j,H (g j 1)<0) ∧ (∀j,j≠0→H (g j 0)<0) ∧ (∀j:Fin n,∀t,H (g j.succ t)<H (g j.castSucc t))):=by
  intro X H reg eq side zero ne
  rcases lt_or_gt_of_ne ne with dec|inc
  · right
    have localStep(i:Fin n)(base:H (g i.castSucc 1)<H (g i.castSucc 0)):∀t,H (g i.succ t)<H (g i.castSucc t):=by
      apply two_original_lifts_of_the_same_physical_path_preserve_their_initial_strict_height_order s N nc unit orth mu _ _ (reg i.succ) (eq _ _)
      change H (g i.succ 0)<H (g i.castSucc 0)
      rw [side];exact base
    have each(j:Fin (n+1)):H (g j 1)<H (g j 0) ∧ H (g j 1)<0:=by
      induction j using Fin.induction with
      | zero=>exact ⟨zero ▸ dec,dec⟩
      | succ i ih=>
        have e:=localStep i ih.1 1
        exact ⟨e.trans_eq (side i).symm,e.trans ih.2⟩
    refine ⟨fun j=>(each j).2,?_,fun i=>localStep i (each i.castSucc).1⟩
    intro j nz
    obtain ⟨i,rfl⟩:=Fin.exists_succ_eq_of_ne_zero nz
    rw [side];exact (each i.castSucc).2
  · left
    have localStep(i:Fin n)(base:H (g i.castSucc 0)<H (g i.castSucc 1)):∀t,H (g i.castSucc t)<H (g i.succ t):=by
      apply two_original_lifts_of_the_same_physical_path_preserve_their_initial_strict_height_order s N nc unit orth mu _ _ (reg i.castSucc) (eq _ _)
      change H (g i.castSucc 0)<H (g i.succ 0)
      rw [side];exact base
    have each(j:Fin (n+1)):H (g j 0)<H (g j 1) ∧ 0<H (g j 1):=by
      induction j using Fin.induction with
      | zero=>exact ⟨zero ▸ inc,inc⟩
      | succ i ih=>
        have e:=localStep i ih.1 1
        exact ⟨(side i).trans_lt e,ih.2.trans e⟩
    refine ⟨fun j=>(each j).2,?_,fun i=>localStep i (each i.castSucc).1⟩
    intro j nz
    obtain ⟨i,rfl⟩:=Fin.exists_succ_eq_of_ne_zero nz
    rw [side];exact (each i.castSucc).2
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.all_edges_in_a_true_material_half_turn_chain_keep_the_order_of_its_first_return

