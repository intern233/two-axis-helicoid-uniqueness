import TwoAxisHelicoid.PaperSpinWholeSurfaceBandSchedule

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Function Metric
open scoped Manifold ContDiff
variable {Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] (S:SpinMorseBandSchedule Y)

def SpinMorseBandSchedule.Interval :=
  {p:(↥S.walls) × (↥S.walls) // p.1.1<p.2.1 ∧ ∀b∈S.walls,b∉Ioo p.1.1 p.2.1}

instance SpinMorseBandSchedule.intervalFinite : Finite S.Interval:=
  inferInstanceAs (Finite {p:(↥S.walls) × (↥S.walls) // p.1.1<p.2.1 ∧ ∀b∈S.walls,b∉Ioo p.1.1 p.2.1})

def SpinMorseBandSchedule.Interval.lo {S:SpinMorseBandSchedule Y} (T:S.Interval):ℝ:=T.1.1.1
def SpinMorseBandSchedule.Interval.hi {S:SpinMorseBandSchedule Y} (T:S.Interval):ℝ:=T.1.2.1
def SpinMorseBandSchedule.Interval.mid {S:SpinMorseBandSchedule Y} (T:S.Interval):ℝ:=(T.lo+T.hi)/2
def SpinMorseBandSchedule.Interval.width {S:SpinMorseBandSchedule Y} (T:S.Interval):ℝ:=(T.hi-T.lo)/2
def SpinMorseBandSchedule.slab (T:S.Interval):Set Y:=S.morse.height ⁻¹' Icc T.lo T.hi

theorem SpinMorseBandSchedule.Interval.positive {S:SpinMorseBandSchedule Y} (T:S.Interval):0<T.width:=by
  change 0<(T.1.2.1-T.1.1.1)/2
  linarith [T.2.1]

theorem SpinMorseBandSchedule.Interval.enlarged {S:SpinMorseBandSchedule Y} (T:S.Interval) :
    ∃ε:ℝ,0<ε ∧ Nonempty (SpinMorseBandPicture S.morse.height T.mid (T.width+ε)) :=
  S.band _ T.1.1.2 _ T.1.2.2 T.2.1 T.2.2

theorem SpinMorseBandSchedule.slab_as_band (T:S.Interval) : S.slab T=spinPhysicalMorseBand S.morse.height T.mid T.width := by
  ext y
  change S.morse.height y∈Icc T.lo T.hi ↔ |S.morse.height y-(T.lo+T.hi)/2|≤(T.hi-T.lo)/2
  rw [abs_le]
  constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith

theorem SpinMorseBandSchedule.interval_at (v:ℝ) (lower:S.lower≤v) (upper:v<S.upper) :
    ∃T:S.Interval,T.lo≤v ∧ v<T.hi := by
  classical
  let left:=S.walls.filter (fun b=>b≤v)
  let right:=S.walls.filter (fun b=>v<b)
  have ln:left.Nonempty:=⟨S.lower,Finset.mem_filter.mpr ⟨S.endpoints.1,lower⟩⟩
  have rn:right.Nonempty:=⟨S.upper,Finset.mem_filter.mpr ⟨S.endpoints.2,upper⟩⟩
  let lo:=left.max' ln
  let hi:=right.min' rn
  have lm:lo∈left:=Finset.max'_mem .. 
  have rm:hi∈right:=Finset.min'_mem ..
  have le:lo≤v:=(Finset.mem_filter.mp lm).2
  have lt:v<hi:=(Finset.mem_filter.mp rm).2
  refine ⟨⟨(⟨lo,(Finset.mem_filter.mp lm).1⟩,⟨hi,(Finset.mem_filter.mp rm).1⟩),le.trans_lt lt,?_⟩,le,lt⟩
  intro b wb bet
  rcases le_or_gt b v with small|big
  · have bl:b≤lo:=Finset.le_max' left b (Finset.mem_filter.mpr ⟨wb,small⟩)
    exact (not_lt_of_ge bl) bet.1
  · have bh:hi≤b:=Finset.min'_le right b (Finset.mem_filter.mpr ⟨wb,big⟩)
    exact (not_lt_of_ge bh) bet.2

theorem SpinMorseBandSchedule.cover : (⋃T:S.Interval,S.slab T)=univ:=by
  apply eq_univ_of_forall
  intro y
  obtain ⟨T,lo,hi⟩:=S.interval_at _ (S.span y).1.le (S.span y).2
  exact mem_iUnion.mpr ⟨T,lo,hi.le⟩

theorem SpinMorseBandSchedule.Interval.disjoint_interiors {S:SpinMorseBandSchedule Y} {T U:S.Interval} (ne:T≠U) :
    T.hi≤U.lo ∨ U.hi≤T.lo := by
  by_contra! overlap
  have tlo:T.lo=U.lo:=by
    rcases lt_trichotomy T.lo U.lo with h|h|h
    · exact False.elim (T.2.2 _ U.1.1.2 ⟨h,overlap.1⟩)
    · exact h
    · exact False.elim (U.2.2 _ T.1.1.2 ⟨h,overlap.2⟩)
  have thi:T.hi=U.hi:=by
    rcases lt_trichotomy T.hi U.hi with h|h|h
    · exact False.elim (U.2.2 _ T.1.2.2 ⟨overlap.1,h⟩)
    · exact h
    · exact False.elim (T.2.2 _ U.1.2.2 ⟨overlap.2,h⟩)
  exact ne (Subtype.ext (Prod.ext (Subtype.ext tlo) (Subtype.ext thi)))

theorem SpinMorseBandSchedule.intersection_levels {T U:S.Interval} (ne:T≠U) {y:Y} (t:y∈S.slab T) (u:y∈S.slab U) :
    (S.morse.height y=T.hi ∧ T.hi=U.lo) ∨ (S.morse.height y=U.hi ∧ U.hi=T.lo) := by
  rcases SpinMorseBandSchedule.Interval.disjoint_interiors ne with x|x
  · exact Or.inl ⟨le_antisymm t.2 (x.trans u.1),le_antisymm x (u.1.trans t.2)⟩
  · exact Or.inr ⟨le_antisymm u.2 (x.trans t.1),le_antisymm x (t.1.trans u.2)⟩

def SpinMorseBandSchedule.assemble (p:Σ T:S.Interval,S.slab T):Y:=p.2.1

theorem SpinMorseBandSchedule.assemble_quotient [T2Space Y] [CompactSpace Y] : IsQuotientMap S.assemble:=by
  let (T:S.Interval):CompactSpace (S.slab T):=isCompact_iff_compactSpace.mp ((isClosed_Icc.preimage S.morse.smooth.continuous).isCompact)
  have cont:Continuous S.assemble:=continuous_sigma_iff.mpr (fun _=>continuous_subtype_val)
  apply cont.isClosedMap.isQuotientMap cont
  intro y
  obtain ⟨T,lo,hi⟩:=S.interval_at _ (S.span y).1.le (S.span y).2
  exact ⟨⟨T,⟨y,lo,hi.le⟩⟩,rfl⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinMorseBandSchedule.assemble_quotient
#print axioms TwoAxisHelicoid.Paper.SpinMorseBandSchedule.intersection_levels
