import TwoAxisHelicoid.PaperSpinAffineParameterTransfer
import Mathlib.Geometry.Manifold.LocalDiffeomorph
noncomputable section
namespace TwoAxisHelicoid.Paper.SpinOddBranchModel
open Set Filter Function Topology
open scoped Topology ContDiff Manifold
local notation "Cp" => 𝓘(ℂ,ℂ)
variable (B:SpinOddBranchModel)

/-- Extrinsic data determining one actual finite patch of the branched
curve. Both inverse identities are equalities of plane coordinates. -/
structure AffinePiece where
  base:Set ℂ
  base_open:IsOpen base
  locus:Set (SpinAffineSheet B.S)
  locus_open:IsOpen locus
  param:ℂ→ℂ × ℂ
  read:(ℂ × ℂ)→ℂ
  equation:∀ z∈base,param z∈spinBranchAffineCurve B.S
  lands:∀ z (h:z∈base),(⟨param z,equation z h⟩:SpinAffineSheet B.S)∈locus
  into:∀p∈locus,read p.val∈base
  recover:∀p∈locus,param (read p.val)=p.val
  section_eq:∀z∈base,read (param z)=z
  param_hol:∀z∈base,AnalyticAt ℂ param z
  read_hol:∀p∈locus,AnalyticAt ℂ read p.val

namespace AffinePiece
variable {B} (P:B.AffinePiece)

def point (z:ℂ):B.Curve:=open Classical in if h:z∈P.base then B.incl ⟨P.param z,P.equation z h⟩ else B.infinity
theorem point_inside {z:ℂ} (h:z∈P.base):P.point z=B.incl ⟨P.param z,P.equation z h⟩:=by simp [point,h]
theorem point_analytic {z:ℂ} (h:z∈P.base):ContMDiffAt Cp Cp ω P.point z:=by
  refine B.physical_parameter_analytic (P.param_hol z h) _ (P.point_inside h) ?_
  filter_upwards [P.base_open.mem_nhds h] with t ht using ⟨_,P.point_inside ht,rfl⟩

def chart:PartialDiffeomorph Cp Cp B.Curve ℂ ω where
  toFun:=P.read ∘ B.xy
  invFun:=P.point
  source:=B.incl '' P.locus
  target:=P.base
  map_source':=by rintro _ ⟨p,hp,rfl⟩;exact P.into p hp
  map_target':=by intro z h;exact ⟨_,P.lands z h,(P.point_inside h).symm⟩
  left_inv':=by
    rintro _ ⟨p,hp,rfl⟩
    exact (P.point_inside (P.into p hp)).trans (congrArg B.incl (Subtype.ext (P.recover p hp)))
  right_inv':=by
    intro z hz
    change P.read (B.xy (P.point z))=z
    rw [P.point_inside hz]
    exact P.section_eq z hz
  open_source:=OnePoint.isOpen_image_coe.mpr P.locus_open
  open_target:=P.base_open
  contMDiffOn_toFun:=by
    rintro _ ⟨p,hp,rfl⟩
    exact (((P.read_hol p hp).contDiffAt.contMDiffAt).comp (B.incl p) (B.physical_xy_analytic p)).contMDiffWithinAt
  contMDiffOn_invFun:=fun _ hz=>(P.point_analytic hz).contMDiffWithinAt

end AffinePiece
end TwoAxisHelicoid.Paper.SpinOddBranchModel
#print axioms TwoAxisHelicoid.Paper.SpinOddBranchModel.AffinePiece.chart
