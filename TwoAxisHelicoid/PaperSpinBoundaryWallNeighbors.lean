import TwoAxisHelicoid.PaperSpinPhysicalFaceSewing

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology
open scoped Manifold ContDiff
variable {Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] {S:SpinMorseBandSchedule Y}

theorem SpinMorseBandSchedule.Interval.same_lo {T U:S.Interval} (eq:T.lo=U.lo):T=U := by
  by_contra ne
  rcases SpinMorseBandSchedule.Interval.disjoint_interiors ne with h|h <;> linarith [show T.lo<T.hi from T.2.1,show U.lo<U.hi from U.2.1]

theorem SpinMorseBandSchedule.Interval.same_hi {T U:S.Interval} (eq:T.hi=U.hi):T=U := by
  by_contra ne
  rcases SpinMorseBandSchedule.Interval.disjoint_interiors ne with h|h <;> linarith [show T.lo<T.hi from T.2.1,show U.lo<U.hi from U.2.1]

theorem SpinMorseBandSchedule.interval_after (S:SpinMorseBandSchedule Y) {b:ℝ} (hb:b∈S.walls) (last:b<S.upper):
    ∃!T:S.Interval,T.lo=b:=by
  obtain ⟨T,lo,hi⟩:=S.interval_at b (S.bounds b hb).1 last
  have eq:T.lo=b:=lo.eq_of_not_lt (fun h=>T.2.2 b hb ⟨h,hi⟩)
  exact ⟨T,eq,fun U ue=>SpinMorseBandSchedule.Interval.same_lo (ue.trans eq.symm)⟩

theorem SpinMorseBandSchedule.interval_before (S:SpinMorseBandSchedule Y) {b:ℝ} (hb:b∈S.walls) (first:S.lower<b):
    ∃!T:S.Interval,T.hi=b:=by
  classical
  let l:=S.walls.filter (fun x=>x<b)
  have ne:l.Nonempty:=⟨S.lower,Finset.mem_filter.mpr ⟨S.endpoints.1,first⟩⟩
  let a:=l.max' ne
  have am:a∈l:=Finset.max'_mem l ne
  obtain ⟨aw,ab⟩:=Finset.mem_filter.mp am
  let T:S.Interval:=⟨(⟨a,aw⟩,⟨b,hb⟩),ab,by
    intro c cw cc
    exact (not_lt_of_ge (Finset.le_max' l c (Finset.mem_filter.mpr ⟨cw,cc.2⟩))) cc.1⟩
  exact ⟨T,rfl,fun U ue=>SpinMorseBandSchedule.Interval.same_hi ue⟩

variable [T2Space Y] (A:SpinMorseModelAssembly S)

abbrev SpinMorseModelAssembly.Ports (up:Bool):= Σ T:S.Interval,A.FaceIndex T up

theorem SpinMorseModelAssembly.port_lt_upper (p:A.Ports true):p.1.hi<S.upper:=by
  have h:=A.sideEval_level p.1 true p.2 0
  change S.morse.height _=p.1.hi at h
  rw [←h];exact (S.span _).2

theorem SpinMorseModelAssembly.lower_lt_port (p:A.Ports false):S.lower<p.1.lo:=by
  have h:=A.sideEval_level p.1 false p.2 0
  change S.morse.height _=p.1.lo at h
  rw [←h];exact (S.span _).1

def SpinMorseModelAssembly.nextWall (p:A.Ports true):S.Interval:=
  (S.interval_after p.1.1.2.2 (A.port_lt_upper p)).exists.choose

def SpinMorseModelAssembly.prevWall (p:A.Ports false):S.Interval:=
  (S.interval_before p.1.1.1.2 (A.lower_lt_port p)).exists.choose

theorem SpinMorseModelAssembly.nextWall_eq (p:A.Ports true):p.1.hi=(A.nextWall p).lo:=
  (Exists.choose_spec (S.interval_after p.1.1.2.2 (A.port_lt_upper p)).exists).symm

theorem SpinMorseModelAssembly.prevWall_eq (p:A.Ports false):(A.prevWall p).hi=p.1.lo:=
  Exists.choose_spec (S.interval_before p.1.1.1.2 (A.lower_lt_port p)).exists

def SpinMorseModelAssembly.paired (p:A.Ports true):A.Ports false:=
  ⟨A.nextWall p,spinCircleUnionPermutation (A.sew (A.nextWall_eq p)) p.2⟩

theorem SpinMorseModelAssembly.paired_over {T U:S.Interval} (wall:T.hi=U.lo) (i:A.FaceIndex T true):
    A.paired ⟨T,i⟩=⟨U,spinCircleUnionPermutation (A.sew wall) i⟩:=by
  let p:A.Ports true:=⟨T,i⟩
  have e:A.nextWall p=U:=SpinMorseBandSchedule.Interval.same_lo ((A.nextWall_eq p).symm.trans wall)
  subst U;rfl

theorem SpinMorseModelAssembly.paired_bijective : Bijective A.paired:=by
  constructor
  · rintro ⟨T,i⟩ ⟨U,j⟩ eq
    let p:A.Ports true:=⟨T,i⟩
    let q:A.Ports true:=⟨U,j⟩
    have same:A.nextWall p=A.nextWall q:=congrArg Sigma.fst eq
    have tu:T=U:=SpinMorseBandSchedule.Interval.same_hi ((A.nextWall_eq p).trans ((congrArg SpinMorseBandSchedule.Interval.lo same).trans (A.nextWall_eq q).symm))
    subst U
    let w:=A.nextWall_eq p
    rw [A.paired_over w i,A.paired_over w j] at eq
    exact congrArg (Sigma.mk T) ((spinCircleUnionPermutation (A.sew w)).injective (Sigma.mk.inj_iff.mp eq).2.eq)
  · intro p
    let w:=A.prevWall_eq p
    let i:=(spinCircleUnionPermutation (A.sew w)).symm p.2
    refine ⟨⟨A.prevWall p,i⟩,?_⟩
    rw [A.paired_over w i]
    exact congrArg (Sigma.mk p.1) ((spinCircleUnionPermutation (A.sew w)).apply_symm_apply p.2)

def SpinMorseModelAssembly.portPairing:A.Ports true ≃ A.Ports false:=Equiv.ofBijective A.paired A.paired_bijective

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinMorseModelAssembly.portPairing
