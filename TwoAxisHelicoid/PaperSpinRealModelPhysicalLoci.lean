import TwoAxisHelicoid.PaperSpinPhysicalSpherePieceCharts
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Complex Metric
open scoped Topology ContDiff Manifold

theorem spinModelCorePiece_locus (g:ℕ) (s:Bool) (p:(SpinOddBranchModel.standardReal g).Curve):p∈spinModelCorePiece g s ↔
    ∃q:SpinAffineSheet (SpinOddBranchModel.standardReal g).S,p=(SpinOddBranchModel.standardReal g).incl q ∧
      q.val.1∈spinStandardCore g ∧ q∈(spinCoreSheet g s).locus:=by
  let B:=SpinOddBranchModel.standardReal g
  let P:=spinCoreSheet g s
  constructor
  · rintro ⟨z,zh,rfl⟩
    obtain ⟨x,rfl,inside⟩:=(spinCoreSphere_complement g z).mp zh
    have h:x∈P.base:=spinStandardCore_within_single_sheets inside
    refine ⟨_,P.point_inside h,inside,P.lands x h⟩
  · rintro ⟨q,rfl,h,qt⟩
    refine ⟨SpinRiemannSphere.finite q.val.1,(spinCoreSphere_complement g _).mpr ⟨_,rfl,h⟩,?_⟩
    exact (P.point_inside (P.into q qt)).trans (congrArg B.incl (Subtype.ext (P.recover q qt)))

theorem spinModelFinitePiece_locus (g:ℕ) (j:Fin g) (p:(SpinOddBranchModel.standardReal g).Curve):p∈spinModelFinitePiece g j ↔
    ∃q:SpinAffineSheet (SpinOddBranchModel.standardReal g).S,p=(SpinOddBranchModel.standardReal g).incl q ∧
      q.val.1∈spinStandardPairDisk j:=by
  let B:=SpinOddBranchModel.standardReal g
  let P:=spinFinitePairChart g j j.isLt
  constructor
  · rintro ⟨z,zh,rfl⟩
    obtain ⟨v,nz,rfl,disk⟩:=(spinPairSphere_complement j z).mp zh
    have h:v∈P.base:=⟨nz,spinStandardPairDisk_local_chart j.isLt disk⟩
    exact ⟨_,P.point_inside h,disk⟩
  · rintro ⟨q,rfl,disk⟩
    have inside:q∈P.locus:=spin_finite_pair_patch_covers j.isLt q disk
    let v:=P.read q.val
    have good:v∈P.base:=P.into q inside
    have r:=P.recover q inside
    have rx:spinJoukowskiBase j v=q.val.1:=congrArg Prod.fst r
    refine ⟨SpinRiemannSphere.finite v,(spinPairSphere_complement j _).mpr ⟨v,good.1,rfl,rx ▸ disk⟩,?_⟩
    exact (P.point_inside good).trans (congrArg B.incl (Subtype.ext r))

theorem spinModelTerminalPiece_locus (g:ℕ) (p:(SpinOddBranchModel.standardReal g).Curve):p∈spinModelTerminalPiece g ↔
    p=(SpinOddBranchModel.standardReal g).infinity ∨
      ∃q:SpinAffineSheet (SpinOddBranchModel.standardReal g).S,p=(SpinOddBranchModel.standardReal g).incl q ∧
        q.val.1∉ball (spinStandardOuterCenter g) (spinStandardOuterRadius g):=by
  let B:=SpinOddBranchModel.standardReal g
  let P:=spinTerminalChartFinite g
  have reg (v:ℂ) (out:SpinRiemannSphere.finite v∉spinTerminalSphereHoles g):v∈P.base:=
    (spinTerminalTarget_finite g v).mp (spin_terminal_piece_target g out)
  have comp (v:ℂ):SpinRiemannSphere.finite v∉spinTerminalSphereHoles g ↔
      spinTerminalBase g v∉ball (spinStandardOuterCenter g) (spinStandardOuterRadius g):=by
    rw [spinTerminalSphereHoles_iff]
    constructor
    · exact fun h hit=>h ⟨v,rfl,hit⟩
    · rintro h ⟨u,e,b⟩
      have vu:v=u:=OnePoint.coe_injective e
      exact h (vu ▸ b)
  constructor
  · rintro ⟨z,zh,rfl⟩
    cases z using OnePoint.rec with
    | infty=>exact Or.inl rfl
    | coe v=>exact Or.inr ⟨_,P.point_inside (reg v zh),(comp v).mp zh⟩
  · rintro (rfl|⟨q,rfl,out⟩)
    · refine ⟨SpinRiemannSphere.infinity,?_,rfl⟩
      intro h
      obtain ⟨v,e,_⟩:=(spinTerminalSphereHoles_iff g _).mp h
      exact OnePoint.infty_ne_coe v e
    · have inside:q∈P.locus:=spin_terminal_covers_exterior q out
      let v:=P.read q.val
      have good:v∈P.base:=P.into q inside
      have r:=P.recover q inside
      have rx:spinTerminalBase g v=q.val.1:=congrArg Prod.fst r
      refine ⟨SpinRiemannSphere.finite v,(comp v).mpr (rx ▸ out),?_⟩
      exact (P.point_inside good).trans (congrArg B.incl (Subtype.ext r))

theorem spinModelPieces_cover (g:ℕ) (p:(SpinOddBranchModel.standardReal g).Curve):
    (∃s:Bool,p∈spinModelCorePiece g s) ∨ (∃j:Fin g,p∈spinModelFinitePiece g j) ∨ p∈spinModelTerminalPiece g:=by
  cases p using OnePoint.rec with
  | infty=>exact Or.inr (Or.inr ((spinModelTerminalPiece_locus g _).mpr (Or.inl rfl)))
  | coe q=>
    by_cases out:q.val.1∈ball (spinStandardOuterCenter g) (spinStandardOuterRadius g)
    · by_cases inside:∃j:Fin g,q.val.1∈spinStandardPairDisk j
      · obtain ⟨j,disk⟩:=inside
        exact Or.inr (Or.inl ⟨j,(spinModelFinitePiece_locus g j _).mpr ⟨q,rfl,disk⟩⟩)
      · have core:q.val.1∈spinStandardCore g:=by
          refine ⟨ball_subset_closedBall out,?_⟩
          rintro holes
          obtain ⟨j,b⟩:=mem_iUnion.mp holes
          obtain ⟨jj,atj⟩:=mem_iUnion.mp b
          exact inside ⟨⟨j,Finset.mem_range.mp jj⟩,ball_subset_closedBall atj⟩
        obtain ⟨s,inside,_⟩:=spin_standard_core_two_sheets g q core
        exact Or.inl ⟨s,(spinModelCorePiece_locus g s _).mpr ⟨q,rfl,core,inside⟩⟩
    · exact Or.inr (Or.inr ((spinModelTerminalPiece_locus g _).mpr (Or.inr ⟨q,rfl,out⟩)))

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinModelFinitePiece_locus
#print axioms TwoAxisHelicoid.Paper.spinModelPieces_cover
