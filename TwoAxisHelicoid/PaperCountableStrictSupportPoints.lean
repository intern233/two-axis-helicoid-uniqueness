import TwoAxisHelicoid.PaperRawUniformForbiddenGraphBalls
import Mathlib.Topology.Bases
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology TopologicalSpace
open scoped Topology ContDiff

/-- A supporting linear function with a positive angular margin, only
in a neighborhood of the given point of the spatial set. -/
def localStrictSupportPoints (S:Set E3):Set E3:=
  {x|x∈S ∧ ∃ (f:E3→L[ℝ]ℝ) (c:ℝ),0<c ∧ ∀ᶠ y in 𝓝 x,y∈S → c*‖y-x‖≤f (y-x)}

/-- Points admitting a strict local supporting cone are countable,
even for an arbitrary nonclosed spatial set. A nearby member of a
countable family of functionals has a unique local minimum in a
member of a countable topological basis. -/
theorem localStrictSupportPoints_countable (S:Set E3):(localStrictSupportPoints S).Countable:=by
  let D:=denseSeq (E3→L[ℝ]ℝ)
  let B:=countableBasis E3
  let X:=localStrictSupportPoints S
  have key (x:X):∃ (n:ℕ) (U:B),x.val∈U.val ∧ ∀ y∈U.val,y∈S → y≠x.val → D n x.val<D n y:=by
    obtain ⟨_,f,c,cp,support⟩:=x.property
    obtain ⟨n,near⟩:=(denseRange_denseSeq (E3→L[ℝ]ℝ)).exists_mem_open isOpen_ball
      (show (ball f c).Nonempty from ⟨f,mem_ball_self cp⟩)
    have diff:‖D n-f‖<c:=by simpa only [D,mem_ball,dist_eq_norm] using near
    obtain ⟨U,base,contains,sub⟩:=(isBasis_countableBasis E3).mem_nhds_iff.mp support
    refine ⟨n,⟨U,base⟩,contains,?_⟩
    intro y hy ys ne
    have d:=sub hy ys
    have pos:0<‖y-x.val‖:=norm_pos_iff.mpr (sub_ne_zero.mpr ne)
    have err:=((D n-f).le_opNorm (y-x.val)).trans_lt (mul_lt_mul_of_pos_right diff pos)
    change |D n (y-x.val)-f (y-x.val)|<c*‖y-x.val‖ at err
    have lower: -(c*‖y-x.val‖)<D n (y-x.val)-f (y-x.val):=(abs_lt.mp err).1
    simp only [map_sub] at lower d
    linarith
  choose n U inside minimum using key
  have inj:Injective (fun x:X=>(n x,U x)):=by
    intro x y eq
    by_contra ne
    have nv:x.val≠y.val:=fun h=>ne (Subtype.ext h)
    have nEq:n x=n y:=congrArg Prod.fst eq
    have uEq:U x=U y:=congrArg Prod.snd eq
    have h1:=minimum x y.val (uEq.symm ▸ inside y) y.property.1 nv.symm
    have h2:=minimum y x.val (uEq ▸ inside x) x.property.1 nv
    rw [nEq] at h1
    exact (not_lt_of_ge h1.le) h2
  exact Set.countable_iff_exists_injective.mpr ⟨_,Encodable.encode_injective.comp inj⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.localStrictSupportPoints_countable
