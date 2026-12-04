import TwoAxisHelicoid.PaperSpinRealModelSheetUnits
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Complex Metric
open scoped Topology ContDiff Manifold

def spinStandardOuterCenter (g:ℕ):ℂ:=(g:ℂ)-1/2
def spinStandardOuterRadius (g:ℕ):ℝ:=(g:ℝ)+1/4
def spinStandardPairDisk (j:ℕ):Set ℂ:=closedBall (spinBranchPairCenter j) (3/4)
def spinStandardCore (g:ℕ):Set ℂ:=closedBall (spinStandardOuterCenter g) (spinStandardOuterRadius g) \
  ⋃ j∈Finset.range g,ball (spinBranchPairCenter j) (3/4)

theorem spinStandardPairDistance (j k:ℕ):dist (spinBranchPairCenter j) (spinBranchPairCenter k)=2*|(j:ℝ)-k|:=by
  rw [dist_eq_norm]
  have eq:spinBranchPairCenter j-spinBranchPairCenter k=((2*((j:ℝ)-k):ℝ):ℂ):=by
    dsimp [spinBranchPairCenter];push_cast;ring
  rw [eq,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]

theorem spinStandardPairSeparation {j k:ℕ} (ne:j≠k):2≤dist (spinBranchPairCenter j) (spinBranchPairCenter k):=by
  rw [spinStandardPairDistance]
  rcases lt_or_gt_of_ne ne with h|h
  · have e:(j:ℝ)+1≤k:=by exact_mod_cast h
    rw [abs_of_nonpos (by linarith)];linarith
  · have e:(k:ℝ)+1≤j:=by exact_mod_cast h
    rw [abs_of_nonneg (by linarith)];linarith

theorem spinStandardPairDisjoint {j k:ℕ} (ne:j≠k):Disjoint (spinStandardPairDisk j) (spinStandardPairDisk k):=by
  apply Set.disjoint_left.mpr
  intro z hj hk
  have jz:dist (spinBranchPairCenter j) z≤3/4:=by simpa only [dist_comm] using (show dist z (spinBranchPairCenter j)≤3/4 from hj)
  have kz:dist z (spinBranchPairCenter k)≤3/4:=hk
  linarith [dist_triangle (spinBranchPairCenter j) z (spinBranchPairCenter k),spinStandardPairSeparation ne]

theorem spinStandardPairInside {g j:ℕ} (h:j<g):spinStandardPairDisk j⊆ball (spinStandardOuterCenter g) (spinStandardOuterRadius g):=by
  intro z hz
  have eq:spinBranchPairCenter j-spinStandardOuterCenter g=((2*(j:ℝ)+1-g:ℝ):ℂ):=by
    dsimp [spinBranchPairCenter,spinStandardOuterCenter];push_cast;ring
  have center:dist (spinBranchPairCenter j) (spinStandardOuterCenter g)≤(g:ℝ)-1:=by
    rw [dist_eq_norm,eq,Complex.norm_real,Real.norm_eq_abs,abs_le]
    have ij:(j:ℝ)+1≤g:=by exact_mod_cast h
    constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) j]
  have jz:dist z (spinBranchPairCenter j)≤3/4:=hz
  change dist z (spinStandardOuterCenter g)<(g:ℝ)+1/4
  linarith [dist_triangle z (spinBranchPairCenter j) (spinStandardOuterCenter g)]

theorem spinStandardCore_within_single_sheets {g:ℕ} {z:ℂ} (hz:z∈spinStandardCore g):
    z∈spinCoreExterior g (Finset.range g):=by
  obtain ⟨outer,holes⟩:=hz
  constructor
  · have m:‖z-spinStandardOuterCenter g‖ ≤ spinStandardOuterRadius g:=by simpa only [mem_closedBall,dist_eq_norm] using outer
    have re: z.re-((g:ℝ)-1/2)=(z-spinStandardOuterCenter g).re:=by simp [spinStandardOuterCenter,Complex.sub_re]
    have le: (z-spinStandardOuterCenter g).re≤‖z-spinStandardOuterCenter g‖:=(abs_le.mp (Complex.abs_re_le_norm _)).2
    dsimp [spinStandardOuterRadius] at m
    change z.re<2*(g:ℝ)
    linarith
  · intro j hj
    have outside:z∉ball (spinBranchPairCenter j) (3/4):=fun h=>holes (mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨hj,h⟩⟩)
    have large:3/4≤‖z-spinBranchPairCenter j‖:=by rw [←dist_eq_norm];exact le_of_not_gt outside
    linarith

theorem spinStandardPairDisk_local_chart {g j:ℕ} (hj:j<g) {z:ℂ} (hz:z∈spinStandardPairDisk j):
    z∈spinCoreExterior g ((Finset.range g).erase j):=by
  have mid:=spinStandardPairInside hj hz
  have re:z.re<2*(g:ℝ):=by
    have m:‖z-spinStandardOuterCenter g‖<spinStandardOuterRadius g:=by simpa only [mem_ball,dist_eq_norm] using mid
    have eq:(z-spinStandardOuterCenter g).re=z.re-((g:ℝ)-1/2):=by simp [spinStandardOuterCenter,Complex.sub_re]
    dsimp [spinStandardOuterRadius] at m
    linarith [(abs_le.mp (Complex.abs_re_le_norm (z-spinStandardOuterCenter g))).2]
  refine ⟨re,?_⟩
  intro k hk
  have ne:k≠j:=(Finset.mem_erase.mp hk).1
  have dis:=Set.disjoint_left.mp (spinStandardPairDisjoint ne.symm) hz
  have far:3/4<‖z-spinBranchPairCenter k‖:=by rw [←dist_eq_norm];exact lt_of_not_ge dis
  linarith

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinStandardCore_within_single_sheets
#print axioms TwoAxisHelicoid.Paper.spinStandardPairDisk_local_chart
