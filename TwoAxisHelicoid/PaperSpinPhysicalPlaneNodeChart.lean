import TwoAxisHelicoid.PaperSpinPhysicalRightOpenChart
import TwoAxisHelicoid.PaperSpinSurfaceModelAssembly

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Manifold
open scoped Manifold ContDiff
local notation "Rp" => 𝓘(ℝ,ℂ)

def SpinMorsePlaneKind.openRegion (k:SpinMorsePlaneKind) (d:ℝ):Set ℂ:=
  match k with
  | .regular=>∅
  | .extremum=>ball 0 (Real.sqrt d)
  | .saddle=>{z | |spinPlanarMorseHeight z|<d}

theorem SpinMorsePlaneKind.openRegion_open (k:SpinMorsePlaneKind) (d:ℝ):IsOpen (k.openRegion d):=by
  cases k with
  | regular=>exact isOpen_empty
  | extremum=>exact isOpen_ball
  | saddle=>exact isOpen_lt spinPlanarMorseHeight_smooth.continuous.abs continuous_const

theorem SpinMorsePlaneKind.openRegion_subset (k:SpinMorsePlaneKind) (d:ℝ):k.openRegion d⊆k.region d:=by
  cases k with
  | regular=>exact Subset.rfl
  | extremum=>exact ball_subset_closedBall
  | saddle=>intro z hz;change |spinPlanarMorseHeight z-0|≤d;simpa only [sub_zero] using hz.le

theorem SpinMorsePlaneKind.region_inside {d D:ℝ} (k:SpinMorsePlaneKind) (dD:d<D) (dp:0<d):k.region d⊆k.openRegion D:=by
  cases k with
  | regular=>exact empty_subset _
  | extremum=>exact closedBall_subset_ball (Real.sqrt_lt_sqrt dp.le dD)
  | saddle=>intro z hz;change |spinPlanarMorseHeight z-0|≤d at hz;change |spinPlanarMorseHeight z|<D;simpa only [sub_zero] using hz.trans_lt dD

theorem SpinMorsePlaneKind.openRegion_height {s D:ℝ} (k:SpinMorsePlaneKind) (ss:s*s=1) (Dp:0<D) {z:ℂ} (hz:z∈k.openRegion D):
    |k.height s z|<D:=by
  cases k with
  | regular=>exact False.elim hz
  | extremum=>
    change |s*‖z‖^2|<D
    rw [abs_mul,spinSaddleSign_abs ss,one_mul,abs_of_nonneg (sq_nonneg _)]
    have h:‖z‖<Real.sqrt D:=by simpa only [mem_ball,dist_zero_right,SpinMorsePlaneKind.openRegion] using hz
    simpa only [Real.sq_sqrt Dp.le] using (sq_lt_sq₀ (norm_nonneg _) (Real.sqrt_nonneg D)).mpr h
  | saddle=>
    change |s*spinPlanarMorseHeight z|<D
    rw [abs_mul,spinSaddleSign_abs ss,one_mul];exact hz

variable {Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [T2Space Y] [Nonempty Y]
  {S:SpinMorseBandSchedule Y} (A:SpinMorseModelAssembly S)

theorem SpinMorseModelAssembly.planeNodeChart (T:S.Interval):
    ∃c:PartialDiffeomorph Rp Rp Y ℂ ∞,c.target=(A.chart T).kind.openRegion (T.width+A.margin T) ∧
      ∀z:(A.chart T).kind.region T.width,c.symm z.1=A.realize ⟨T,Sum.inr z⟩:=by
  let P:=A.chart T
  let D:=T.width+A.margin T
  have big:T.width<D:=lt_add_of_pos_right _ (A.positive T)
  have inc:=P.kind.openRegion_subset D
  let H:=P.parametrization
  let U:=P.kind.openRegion D
  have ins (z:U):spinRightChartRead H inc z∈interior (spinPhysicalMorseBand S.morse.height T.mid D):=by
    let y:=spinRightChartInsert H inc z
    have data:=P.level y
    have co:H y=Sum.inr (inclusion inc z):=H.apply_symm_apply _
    change P.kind.read P.sign (H y)=S.morse.height y.1-T.mid at data
    rw [co] at data
    have lt:=P.kind.openRegion_height P.sign_sq (T.positive.trans big) z.2
    change P.kind.height P.sign z.1=_ at data
    rw [data] at lt
    let O:Set Y:={q | |S.morse.height q-T.mid|<D}
    have oo:IsOpen O:=isOpen_lt (S.morse.smooth.continuous.sub continuous_const).abs continuous_const
    have sub:O⊆spinPhysicalMorseBand S.morse.height T.mid D:=fun q h=>show |S.morse.height q-T.mid|≤D from (show |S.morse.height q-T.mid|<D from h).le
    exact interior_maximal sub oo lt
  have patch (z:U):SpinPhysicalRightPatch _ _ _ _ H (spinRightChartInsert H inc z):=by
    rcases P.smooth (spinRightChartInsert H inc z) with ⟨i,θ,t,F,G,eq,_⟩|yes
    · change H (H.symm _) = Sum.inl _ at eq
      rw [H.apply_symm_apply] at eq;cases eq
    · exact yes
  obtain ⟨c,_,tar,act⟩:=spinPhysical_right_open_chart H (P.kind.openRegion_open D) inc ins patch
  exact ⟨c,tar,fun z=>act ⟨z.1,P.kind.region_inside big T.positive z.2⟩⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinMorseModelAssembly.planeNodeChart
