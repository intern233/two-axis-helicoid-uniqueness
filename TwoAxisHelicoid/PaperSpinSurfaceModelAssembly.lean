import TwoAxisHelicoid.PaperSpinMorseAdjacentSlabs
import TwoAxisHelicoid.PaperSpinMorseCropParametrization

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric Function
open scoped Manifold ContDiff

variable {Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] {S:SpinMorseBandSchedule Y}

structure SpinMorseModelAssembly (S:SpinMorseBandSchedule Y) where
  margin : S.Interval→ℝ
  positive : ∀T,0<margin T
  chart : ∀T:S.Interval,SpinMorseBandPicture S.morse.height T.mid (T.width+margin T)

def SpinMorseBandSchedule.modelAssembly (S:SpinMorseBandSchedule Y) : SpinMorseModelAssembly S := by
  choose e ep H using (fun T:S.Interval=>T.enlarged)
  exact ⟨e,ep,fun T=>(H T).some⟩

variable (A:SpinMorseModelAssembly S)

abbrev SpinMorseModelAssembly.Piece (T:S.Interval) := SpinMorseModelParameter (A.chart T).kind (A.chart T).index T.width

instance SpinMorseModelAssembly.compactPiece (T:S.Interval) : CompactSpace (A.Piece T) := by
  let _ : Finite (A.chart T).index:=(A.chart T).finite_index
  let _ : CompactSpace ((A.chart T).kind.region T.width):=isCompact_iff_compactSpace.mp (spinMorsePlane_compact _ (fun eq=>by linarith [(A.chart T).small_saddle eq,A.positive T]))
  exact inferInstanceAs (CompactSpace (SpinSaddleCylinders (A.chart T).index T.width ⊕ (A.chart T).kind.region T.width))

variable [T2Space Y]

def SpinMorseModelAssembly.slabChart (T:S.Interval) : A.Piece T ≃ₜ S.slab T :=
  ((A.chart T).cropHomeomorph T.positive (le_add_of_nonneg_right (A.positive T).le)).trans (Homeomorph.setCongr (S.slab_as_band T).symm)

def SpinMorseModelAssembly.realize (p:Σ T:S.Interval,A.Piece T) : Y := (A.slabChart p.1 p.2).1

theorem SpinMorseModelAssembly.realize_level (T:S.Interval) (p:A.Piece T) :
    S.morse.height (A.realize ⟨T,p⟩)=T.mid+(A.chart T).kind.read (A.chart T).sign p := by
  have h:= (A.chart T).cropHomeomorph_level T.positive (le_add_of_nonneg_right (A.positive T).le) p
  change S.morse.height ((A.chart T).cropHomeomorph T.positive (le_add_of_nonneg_right (A.positive T).le) p).1=_
  linarith

theorem SpinMorseModelAssembly.realize_quotient : IsQuotientMap A.realize := by
  have ct:Continuous A.realize:=continuous_sigma_iff.mpr (fun T=>continuous_subtype_val.comp (A.slabChart T).continuous)
  apply ct.isClosedMap.isQuotientMap ct
  intro y
  obtain ⟨T,lo,hi⟩:=S.interval_at _ (S.span y).1.le (S.span y).2
  let x:S.slab T:=⟨y,lo,hi.le⟩
  exact ⟨⟨T,(A.slabChart T).symm x⟩,congrArg Subtype.val ((A.slabChart T).apply_symm_apply x)⟩

theorem SpinMorseModelAssembly.realize_injective_on_piece (T:S.Interval):Injective (fun p:A.Piece T=>A.realize ⟨T,p⟩) :=
  Subtype.val_injective.comp (A.slabChart T).injective

theorem SpinMorseModelAssembly.realize_common_boundary {T U:S.Interval} (ne:T≠U) {x:A.Piece T} {y:A.Piece U}
    (eq:A.realize ⟨T,x⟩=A.realize ⟨U,y⟩) :
    (T.hi=U.lo ∧ (A.chart T).kind.read (A.chart T).sign x=T.width ∧ (A.chart U).kind.read (A.chart U).sign y= -U.width) ∨
    (U.hi=T.lo ∧ (A.chart U).kind.read (A.chart U).sign y=U.width ∧ (A.chart T).kind.read (A.chart T).sign x= -T.width) := by
  have lt:=A.realize_level T x
  have lu:=A.realize_level U y
  rw [←eq] at lu
  have inT:A.realize ⟨T,x⟩∈S.slab T:=(A.slabChart T x).2
  have inU:A.realize ⟨T,x⟩∈S.slab U:=eq ▸ (A.slabChart U y).2
  rcases S.intersection_levels ne inT inU with ⟨hd,wall⟩|⟨hd,wall⟩
  · left
    dsimp [SpinMorseBandSchedule.Interval.mid,SpinMorseBandSchedule.Interval.width] at lt lu ⊢
    exact ⟨wall,by linarith,by linarith⟩
  · right
    dsimp [SpinMorseBandSchedule.Interval.mid,SpinMorseBandSchedule.Interval.width] at lt lu ⊢
    exact ⟨wall,by linarith,by linarith⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinMorseModelAssembly.realize_quotient
#print axioms TwoAxisHelicoid.Paper.SpinMorseModelAssembly.realize_common_boundary
