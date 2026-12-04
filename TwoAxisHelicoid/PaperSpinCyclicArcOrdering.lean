import TwoAxisHelicoid.PaperSpinOrientedCircleParameters
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Function
open scoped Topology ContDiff

theorem spin_parameter_int_shift (x:ℝ) (n:ℤ) : ((x+(n:ℝ):ℝ):OrientationCircle)=x := by
  have per:Periodic (fun r:ℝ=>(r:OrientationCircle)) 1:=AddCircle.coe_add_period 1
  simpa only [zsmul_eq_mul,mul_one] using per.zsmul n x

theorem spin_cyclic_order_two_closed_arcs {a b c d:ℝ} (ab:a≤b) (cd:c≤d)
    (apart:Disjoint ((fun r:ℝ=>(r:OrientationCircle)) '' Icc a b) ((fun r:ℝ=>(r:OrientationCircle)) '' Icc c d)):
    ∃n:ℤ,b<c+(n:ℝ) ∧ d+(n:ℝ)<a+1 := by
  let n:ℤ:= -⌊c-a⌋
  have ca:a≤c+(n:ℝ) :=by dsimp [n];rw [Int.cast_neg];linarith [Int.floor_le (c-a)]
  have ca':c+(n:ℝ)<a+1 :=by dsimp [n];rw [Int.cast_neg];linarith [Int.lt_floor_add_one (c-a)]
  refine ⟨n,?_,?_⟩
  · by_contra! bad
    have hit:((c+(n:ℝ):ℝ):OrientationCircle)∈(fun r:ℝ=>(r:OrientationCircle)) '' Icc a b:=⟨c+n,⟨ca,bad⟩,rfl⟩
    apply disjoint_left.mp apart hit
    exact ⟨c,left_mem_Icc.mpr cd,(spin_parameter_int_shift c n).symm⟩
  · by_contra! bad
    have hit:(a:OrientationCircle)∈(fun r:ℝ=>(r:OrientationCircle)) '' Icc a b:=⟨a,left_mem_Icc.mpr ab,rfl⟩
    apply disjoint_left.mp apart hit
    let r:=a+1-(n:ℝ)
    have eq:r+(n:ℝ)=a+1:=by dsimp [r];ring
    refine ⟨r,⟨by dsimp [r];linarith,by dsimp [r];linarith⟩,?_⟩
    exact (spin_parameter_int_shift r n).symm.trans ((congrArg (fun x:ℝ=>(x:OrientationCircle)) eq).trans (AddCircle.coe_add_period 1 a))

theorem spin_oriented_arc_interval_image {g:ℝ→ℝ} {a b:ℝ} (ab:a≤b) (cg:ContinuousOn g (Icc a b)) (mon:MonotoneOn g (Icc a b)) :
    g '' Icc a b=Icc (g a) (g b) := by
  apply Subset.antisymm
  · rintro _ ⟨t,ht,rfl⟩
    exact ⟨mon (left_mem_Icc.mpr ab) ht ht.1,mon ht (right_mem_Icc.mpr ab) ht.2⟩
  · exact intermediate_value_Icc ab cg

theorem spin_forward_intervals_cover_circle {X:Type*} (u:OrientationCircle→X) (a:ℝ) :
    (fun r:ℝ=>u (r:OrientationCircle)) '' Icc a (a+1)=range u := by
  apply Subset.antisymm
  · rintro _ ⟨t,_,rfl⟩;exact ⟨(t:OrientationCircle),rfl⟩
  · rintro _ ⟨q,rfl⟩
    let t:=AddCircle.equivIco 1 a q
    exact ⟨t.val,⟨t.2.1,t.2.2.le⟩,congrArg u (AddCircle.coe_equivIco (a:=a) (y:=q))⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_cyclic_order_two_closed_arcs
#print axioms TwoAxisHelicoid.Paper.spin_forward_intervals_cover_circle
