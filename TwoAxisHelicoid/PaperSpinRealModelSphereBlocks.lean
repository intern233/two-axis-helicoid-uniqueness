import TwoAxisHelicoid.PaperSpinSphericalCutAssembly
import TwoAxisHelicoid.PaperSpinRealModelPhysicalIntersections
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex
open scoped Manifold ContDiff
local notation "Rp" => 𝓘(ℝ,ℂ)

def spinModelCoreBlock (g:ℕ):SpinHoledSphere (Option (Fin g)) where
  disk:=spinCoreHoleDisk g
  cut:=spinCoreHoleRadius g
  positive i:=(spinCoreHoleRoom g i).1
  margin i:=(spinCoreHoleRoom g i).2
  apart _ _:=spinCoreHoleDisjoint g

def spinModelPairBlock:SpinHoledSphere Bool where
  disk:=spinFinitePairSphereDisk
  cut:=fun _=>4/3
  positive _:=by norm_num
  margin i:=by change (4/3:ℝ)<3/2;norm_num
  apart i j h:=by cases i <;> cases j <;> first | exact False.elim (h rfl) | exact spin_finite_pair_disks_disjoint | exact spin_finite_pair_disks_disjoint.symm

def spinModelTerminalBlock (g:ℕ):SpinHoledSphere Bool where
  disk:=spinTerminalSphereDisk g
  cut:=fun _=>spinStandardOuterRadius g
  positive _:=by dsimp [spinStandardOuterRadius];positivity
  margin i:=by change spinStandardOuterRadius g<spinStandardOuterRadius g+1/8;linarith
  apart i j h:=by cases i <;> cases j <;> first | exact False.elim (h rfl) | exact spin_terminal_disks_disjoint g | exact (spin_terminal_disks_disjoint g).symm

theorem spin_bool_set_union {Y:Type} (f:Bool→Set Y):(⋃s,f s)=f false∪f true:=by
  ext p;constructor
  · intro hit
    obtain ⟨s,hs⟩:=mem_iUnion.mp hit
    cases s
    · exact Or.inl hs
    · exact Or.inr hs
  · rintro (h|h)
    · exact mem_iUnion.mpr ⟨false,h⟩
    · exact mem_iUnion.mpr ⟨true,h⟩

theorem spinModelCoreBlock_core (g:ℕ):(spinModelCoreBlock g).core=(spinCoreSphereHoles g)ᶜ:=rfl

theorem spinModelPairBlock_core:spinModelPairBlock.core=spinPairSphereHolesᶜ:=by
  rw [SpinHoledSphere.core,spin_bool_set_union];rfl

theorem spinModelTerminalBlock_core (g:ℕ):(spinModelTerminalBlock g).core=(spinTerminalSphereHoles g)ᶜ:=by
  rw [SpinHoledSphere.core,spin_bool_set_union];rfl

abbrev SpinModelVertex (g:ℕ):=Bool⊕Option (Fin g)
def SpinModelPort (g:ℕ):SpinModelVertex g→Type
  | .inl _=>Option (Fin g)
  | .inr _=>Bool

def spinModelBlock (g:ℕ):(v:SpinModelVertex g)→SpinHoledSphere (SpinModelPort g v)
  | .inl _=>spinModelCoreBlock g
  | .inr none=>spinModelTerminalBlock g
  | .inr (some _)=>spinModelPairBlock

def spinModelSphereChart (g:ℕ):SpinModelVertex g→PartialDiffeomorph Rp Rp (SpinOddBranchModel.standardReal g).Curve SpinRiemannSphere ∞
  | .inl s=>spinRealUnderlyingPartial (spinCoreSheet g s).sphereChart
  | .inr none=>spinRealUnderlyingPartial (spinTerminalSphereChart g)
  | .inr (some j)=>spinRealUnderlyingPartial (spinFinitePairChart g j j.isLt).sphereChart

theorem spinModelBlock_core_piece (g:ℕ) (s:Bool):spinSphericalPiece (spinModelBlock g (.inl s)) (spinModelSphereChart g (.inl s))=spinModelCorePiece g s:=rfl

theorem spinModelBlock_edge_piece (g:ℕ) (i:Option (Fin g)):spinSphericalPiece (spinModelBlock g (.inr i)) (spinModelSphereChart g (.inr i))=spinModelEdgePiece g i:=by
  cases i with
  | none=>exact congrArg (fun K=>(spinTerminalSphereChart g).symm '' K) (spinModelTerminalBlock_core g)
  | some j=>exact congrArg (fun K=>(spinFinitePairChart g j j.isLt).sphereChart.symm '' K) spinModelPairBlock_core

theorem spinModelBlock_core_port (g:ℕ) (s:Bool) (i:Option (Fin g)):
    spinSphericalPort (spinModelBlock g (.inl s)) (spinModelSphereChart g (.inl s)) i=spinSignedPhysicalPort g s i:=spinModelCorePort_eq g s i

theorem spinModelBlock_edge_port (g:ℕ) (s:Bool) (i:Option (Fin g)):
    spinSphericalPort (spinModelBlock g (.inr i)) (spinModelSphereChart g (.inr i)) (show SpinModelPort g (.inr i) from s)=spinSignedPhysicalPort g s i:=by
  cases i with
  | none=>exact spinModelTerminalPort_eq g s
  | some j=>exact spinModelFinitePort_eq g j s

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinModelBlock_edge_piece
#print axioms TwoAxisHelicoid.Paper.spinModelBlock_edge_port
