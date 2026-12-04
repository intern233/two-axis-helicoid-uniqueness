import TwoAxisHelicoid.PaperSpinTwoSphericalPieces
import TwoAxisHelicoid.PaperSpinSphereCircularHoleLoci
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex
open scoped ContDiff Manifold

def spinConcentricAnnulus {r t:ℝ} (rp:0<r) (gap:r<t):SpinHoledSphere Bool:=by
  let a:ℝ:=(2*r+t)/3
  let b:ℝ:=(r+2*t)/3
  have ra:r<a:=by dsimp [a];linarith
  have ab:a<b:=by dsimp [a,b];linarith
  have bt:b<t:=by dsimp [b];linarith
  have ap:=rp.trans ra
  have bp:=ap.trans ab
  let D:Bool→SpinParamDisk SpinRiemannSphere:=fun s=>if s then SpinRiemannSphere.exteriorDisk 0 b⁻¹ (inv_pos.mpr bp) else SpinRiemannSphere.affineDisk 0 a ap
  let c:Bool→ℝ:=fun s=>if s then t⁻¹ else r
  have separate:Disjoint ((D false).disk a) ((D true).disk b⁻¹):=by
    rw [show (D false).disk a=SpinRiemannSphere.finite '' closedBall (0:ℂ) a from SpinRiemannSphere.affineDisk_closed _ ap _]
    apply Set.disjoint_left.mpr
    rintro _ ⟨z,hz,rfl⟩ e
    have hi:b≤dist z 0:=(SpinRiemannSphere.exteriorDisk_closed_finite 0 z (inv_pos.mpr bp) bp).mp e
    exact ab.not_ge (hi.trans hz)
  refine { disk:=D
           cut:=c
           positive:=?_
           margin:=?_
           apart:=?_ }
  · intro s;cases s
    · exact rp
    · exact inv_pos.mpr (rp.trans gap)
  · intro s;cases s
    · exact ra
    · exact inv_strictAnti₀ bp bt
  · intro i j ne;cases i <;> cases j <;> first | exact False.elim (ne rfl) | exact separate | exact separate.symm

theorem spinConcentricAnnulus_core {r t:ℝ} (rp:0<r) (gap:r<t):(spinConcentricAnnulus rp gap).core=
    SpinRiemannSphere.finite '' {z:ℂ|r≤‖z‖ ∧ ‖z‖≤t}:=by
  let A:=spinConcentricAnnulus rp gap
  have inside (z:ℂ):SpinRiemannSphere.finite z∈A.openHole false ↔ ‖z‖<r:=by
    change SpinRiemannSphere.finite z∈spinDiskInterior (SpinRiemannSphere.affineDisk 0 _ _) r ↔ _
    have inj:Injective SpinRiemannSphere.finite:=OnePoint.coe_injective
    rw [SpinRiemannSphere.affineDisk_open,inj.mem_set_image,mem_ball,dist_zero_right]
  have outside (z:ℂ):SpinRiemannSphere.finite z∈A.openHole true ↔ t<‖z‖:=by
    have tp:=rp.trans gap
    have e:=SpinRiemannSphere.exteriorDisk_open_finite 0 z (R:=((r+2*t)/3)⁻¹) (by positivity) (rp.trans gap)
    rw [dist_zero_right] at e;exact e
  ext p
  cases p using OnePoint.rec with
  | infty=>
    have q:SpinRiemannSphere.infinity∈A.openHole true:=SpinRiemannSphere.exteriorDisk_contains_infinity 0 _ (inv_pos.mpr (rp.trans gap))
    constructor
    · intro no;exact False.elim (no (mem_iUnion.mpr ⟨true,q⟩))
    · rintro ⟨z,_,e⟩;exact False.elim (OnePoint.coe_ne_infty z e)
  | coe z=>
    change SpinRiemannSphere.finite z∉⋃i,A.openHole i ↔ SpinRiemannSphere.finite z∈SpinRiemannSphere.finite '' _
    have inj:Injective SpinRiemannSphere.finite:=OnePoint.coe_injective
    rw [spin_bool_set_union,mem_union,inside,outside,inj.mem_set_image,not_or]
    exact and_congr not_lt not_lt

theorem spinConcentricAnnulus_circle {r t:ℝ} (rp:0<r) (gap:r<t) (s:Bool):
    (spinConcentricAnnulus rp gap).circle s=SpinRiemannSphere.finite '' sphere 0 (if s then t else r):=by
  ext p;cases s
  · constructor
    · rintro ⟨z,hz,rfl⟩;exact ⟨z,hz,((SpinRiemannSphere.affine_parameter_inverse 0 z).trans (congrArg SpinRiemannSphere.finite (add_zero _))).symm⟩
    · rintro ⟨z,hz,rfl⟩;exact ⟨z,hz,(SpinRiemannSphere.affine_parameter_inverse 0 z).trans (congrArg SpinRiemannSphere.finite (add_zero _))⟩
  · have tp:=rp.trans gap
    constructor
    · rintro ⟨v,hv,rfl⟩
      have n:‖v‖=t⁻¹:=by change dist v 0=t⁻¹ at hv;simpa only [dist_zero_right] using hv
      have nz:v≠0:=norm_pos_iff.mp (n.symm ▸ inv_pos.mpr tp)
      refine ⟨v⁻¹,?_,((SpinRiemannSphere.exterior_parameter_inverse 0 nz).trans (congrArg SpinRiemannSphere.finite (add_zero _))).symm⟩
      change dist v⁻¹ 0=t
      rw [dist_zero_right,norm_inv,n,inv_inv]
    · rintro ⟨z,hz,rfl⟩
      have n:‖z‖=t:=by change dist z 0=t at hz;simpa only [dist_zero_right] using hz
      have nz:z≠0:=norm_pos_iff.mp (n.symm ▸ tp)
      refine ⟨z⁻¹,?_,(SpinRiemannSphere.exterior_parameter_inverse 0 (inv_ne_zero nz)).trans (by rw [inv_inv,add_zero])⟩
      change dist z⁻¹ 0=t⁻¹
      rw [dist_zero_right,norm_inv,n]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinConcentricAnnulus_core
#print axioms TwoAxisHelicoid.Paper.spinConcentricAnnulus_circle
