import TwoAxisHelicoid.PaperSpinPairedJoukowski
import TwoAxisHelicoid.PaperSpinAffinePieceParameters
import TwoAxisHelicoid.PaperSpinStandardBranchBaseDomain
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Complex Metric
open scoped Topology ContDiff Manifold
local notation "Cp" => 𝓘(ℂ,ℂ)

/-- The full preimage of the j-th pair disk uses one Joukowski coordinate;
its ambient plane model is the twice-punctured sphere. The open chart
contains both ramification points and an exterior collar. -/
def spinFinitePairChart (g j:ℕ) (hj:j<g):(SpinOddBranchModel.standardReal g).AffinePiece:=by
  let B:=SpinOddBranchModel.standardReal g
  let J:=(Finset.range g).erase j
  let U:=spinCoreExterior g J
  let u:=spinCoreUnit g J
  let X:=spinJoukowskiBase j
  let S:=spinJoukowskiRoot
  let A:Set ℂ:={v | v≠0 ∧ X v∈U}
  let L:Set (SpinAffineSheet B.S):={p | p.val.1∈U}
  let param:=fun v=>(X v,u (X v)*S v)
  let reading:=fun (p:ℂ × ℂ)=>spinJoukowskiInverse j p.1 (p.2/u p.1)
  have opU:IsOpen U:=spinCoreExterior_open _ _
  have opA:IsOpen A:=by
    apply isOpen_iff_mem_nhds.mpr
    rintro v ⟨nonzero,inside⟩
    exact Filter.Eventually.and (isOpen_compl_singleton.mem_nhds nonzero)
      ((spinJoukowski_analytic j nonzero).1.continuousAt (opU.mem_nhds inside))
  have opL:IsOpen L:=opU.preimage (continuous_fst.comp continuous_subtype_val)
  have rule (t) (inside:t∈U):u t^2*spinBranchPairPolynomial j t=spinBranchPolynomial B.S t:=
    spin_reduced_pair_unit_square hj inside
  have eqn (v) (hv:v∈A):param v∈spinBranchAffineCurve B.S:=by
    change (u (X v)*S v)^2=spinBranchPolynomial B.S (X v)
    rw [mul_pow,show S v^2=spinBranchPairPolynomial j (X v) from spinJoukowski_equation j hv.1,rule _ hv.2]
  have reduced (p:SpinAffineSheet B.S) (hp:p∈L):(p.val.2/u p.val.1)^2=spinBranchPairPolynomial j p.val.1:=by
    rw [div_pow,p.property,←rule _ hp]
    exact mul_div_cancel_left₀ _ (pow_ne_zero _ (spinCoreUnit_good g J hp).2.1)
  have back (p:SpinAffineSheet B.S) (hp:p∈L):=
    spinJoukowski_inverse_formula j (reduced p hp)
  refine ⟨A,opA,L,opL,param,reading,eqn,(fun _ h=>h.2),?_,?_,?_,?_,?_⟩
  · intro p hp
    obtain ⟨nz,_,xr,_⟩:=back p hp
    change X (reading p.val)=p.val.1 at xr
    exact ⟨nz,xr.symm ▸ (show p.val.1∈U from hp)⟩
  · intro p hp
    obtain ⟨_,_,xr,sr⟩:=back p hp
    refine Prod.ext xr ?_
    change u (X (reading p.val))*S (reading p.val)=p.val.2
    change X (reading p.val)=p.val.1 at xr
    change S (reading p.val)=p.val.2/u p.val.1 at sr
    rw [xr,sr]
    have nz:u p.val.1≠0:=(spinCoreUnit_good g J hp).2.1
    field_simp
  · intro v hv
    have nz:u (X v)≠0:=(spinCoreUnit_good _ _ hv.2).2.1
    change spinJoukowskiInverse j (X v) (u (X v)*S v/u (X v))=v
    rw [mul_div_cancel_left₀ _ nz]
    exact spinJoukowski_read j v
  · intro v hv
    obtain ⟨xh,sh⟩:=spinJoukowski_analytic j hv.1
    exact xh.prod (((spinCoreUnit_good g J hv.2).1.comp xh).mul sh)
  · intro p hp
    have fs:AnalyticAt ℂ Prod.fst p.val:=analyticAt_fst
    have us:AnalyticAt ℂ (u ∘ Prod.fst) p.val:=(spinCoreUnit_good g J hp).1.comp fs
    exact analyticAt_const.mul ((fs.sub analyticAt_const).add (analyticAt_snd.div us (spinCoreUnit_good g J hp).2.1))

theorem spin_finite_pair_patch_covers {g j:ℕ} (hj:j<g) (q:SpinAffineSheet (SpinOddBranchModel.standardReal g).S)
    (h:q.val.1∈spinStandardPairDisk j):q∈(spinFinitePairChart g j hj).locus:=
  spinStandardPairDisk_local_chart hj h

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinFinitePairChart
#print axioms TwoAxisHelicoid.Paper.spin_finite_pair_patch_covers
