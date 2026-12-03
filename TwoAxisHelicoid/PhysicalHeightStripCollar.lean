import TwoAxisHelicoid.PhysicalStripTransversality
import TwoAxisHelicoid.HeightStripRectangle
import TwoAxisHelicoid.GraphRectanglePeripheralLoop
import TwoAxisHelicoid.CylindricalBoundaryPoleEnd

namespace TwoAxisHelicoid
open Complex Set Filter Topology
open scoped RealInnerProductSpace ContDiff Topology

/-- A transverse radius level of the two outward imaginary rays
produces actual physical cap arcs and a peripheral annulus in the height
coordinate. All four arcs are checked in that single coordinate. -/
theorem physical_height_strip_collar_of_levels {Y : ℂ → Fin 3 → ℝ} {R h b : ℝ}
    (hp : 0<h) (far : R<h)
    (L : StripRadiusLevelGraphs (fun i x t => spatialGraphProjection 0 1 (Y (stripHeightPoint i x t))) (-h) h R)
    (height : ∀ z : ℂ, R<‖z‖ → Y z 2=b+z.re)
    (data : ∀ z : ℂ, R<‖z‖ →
      ComplexNull (immersionComplexCoefficient Y z) ∧ immersionComplexCoefficient Y z 2≠0 ∧
      HasFDerivAt Y (nullRealDerivative (weierstrassTriple (immersionGaussMap Y z) 1)) z) :
    Nonempty (PunctureCylinderCollar Y {z : ℂ | R<‖z‖}) := by
  let x := heightStripAbscissa h
  have cx : Continuous x := by unfold x heightStripAbscissa; fun_prop
  have hx (v : unitInterval) : x v∈Icc (-h) h := height_strip_abscissa_mem hp.le v
  let time (i : Bool) : C(unitInterval,ℝ) := ⟨fun v => L.crossing i (x v),(L.continuous i).comp_continuous cx hx⟩
  let p := time false
  let q := time true
  have pos (v : unitInterval) : 0<p v ∧ 0<q v := ⟨(L.outer false _ (hx v)).2,(L.outer true _ (hx v)).2⟩
  let A := heightStripRectangle h p q
  let tag (i : Bool) : unitInterval := if i then 1 else 0
  let cap (i : Bool) := heightStripCap (x (tag i)) (p (tag i)) (q (tag i))
  let left : C(unitInterval,ℂ) := ⟨fun v => A (0,v),A.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let right : C(unitInterval,ℂ) := ⟨fun v => A (1,v),A.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have xEnd (i : Bool) : x (tag i)= -h ∨ x (tag i)=h := by
    cases i
    · left; simp [x,tag,heightStripAbscissa]
    · right; norm_num [x,tag,heightStripAbscissa]
  have capRe (i : Bool) (s : ℝ) : (cap i s).re=x (tag i) := (height_strip_cap_parts _ _ _ _).1
  have capIn (i : Bool) (s : ℝ) : R<‖cap i s‖ := by
    have d := abs_re_le_norm (cap i s)
    rw [capRe] at d
    rcases xEnd i with eq|eq <;> exact far.trans_le (by simpa [eq,abs_of_pos hp] using d)
  have compare (i : Bool) (a P Q s t : ℝ) (eq : (1-s)*P-s*Q=if i then -t else t) :
      heightStripCap a P Q s=stripHeightPoint i a t := Complex.ext
    ((height_strip_cap_parts _ _ _ _).1.trans (strip_height_point_parts _ _ _).1.symm)
    (((height_strip_cap_parts _ _ _ _).2.trans eq).trans (strip_height_point_parts _ _ _).2.symm)
  have leftEq (v : unitInterval) : left v=stripHeightPoint false (x v) (p v) := compare false _ _ _ _ _ (by simp)
  have rightEq (v : unitInterval) : right v=stripHeightPoint true (x v) (q v) := compare true _ _ _ _ _ (by simp)
  have xSides (v : unitInterval) : (left v).re=x v ∧ (right v).re=x v := by
    rw [leftEq,rightEq]
    exact ⟨(strip_height_point_parts _ _ _).1,(strip_height_point_parts _ _ _).1⟩
  have ySides (v : unitInterval) : (left v).im=p v ∧ (right v).im= -q v := by
    rw [leftEq,rightEq]
    exact ⟨(strip_height_point_parts _ _ _).2,(strip_height_point_parts _ _ _).2⟩
  have inside (v : unitInterval) : R<‖left v‖ ∧ R<‖right v‖ := by
    have l := abs_im_le_norm (left v)
    have r := abs_im_le_norm (right v)
    rw [(ySides v).1,abs_of_pos (pos v).1] at l
    rw [(ySides v).2,abs_neg,abs_of_pos (pos v).2] at r
    exact ⟨(L.outer false _ (hx v)).1.trans_le l,(L.outer true _ (hx v)).1.trans_le r⟩
  have caps (i : Bool) (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : ‖levelHorizontalProjection (Y (cap i s))‖≤L.radius := by
    let v := tag i
    let y := (1-s)*p v-s*q v
    have range := height_strip_cap_bounds (pos v).1.le (pos v).2.le (⟨s,hs⟩:unitInterval)
    by_cases upper : 0≤y
    · have e : cap i s=stripHeightPoint false (x v) y := compare false _ _ _ _ _ rfl
      rw [e]
      exact L.caps false _ (xEnd i) y ⟨upper,range.2⟩
    · have e : cap i s=stripHeightPoint true (x v) (-y) := compare true _ _ _ _ _ (neg_neg _).symm
      rw [e]
      exact L.caps true _ (xEnd i) (-y) ⟨(neg_nonneg.mpr (le_of_not_ge upper)),by
        change -y≤q v
        have bound : -q v≤y := range.1
        linarith⟩
  let S : PhysicalCylinderSections Y {z : ℂ | R<‖z‖} := {
    cap := cap
    capIn := fun i s _ => capIn i s
    capSmooth := fun i s _ => ((height_strip_cap_regular _ (pos (tag i)).1 (pos (tag i)).2).1.of_le (by simp)).contDiffAt
    capSpeed := fun i s _ => (height_strip_cap_regular _ (pos (tag i)).1 (pos (tag i)).2).2.2 s
    capSimple := fun i => (height_strip_cap_regular _ (pos (tag i)).1 (pos (tag i)).2).2.1.injOn
    height := fun i => b+x (tag i)
    capLevel := fun i s _ => .of_forall (fun t => (height _ (capIn i t)).trans (congrArg (b+·) (capRe i t)))
    left := left
    right := right
    leftIn := fun v => (inside v).1
    rightIn := fun v => (inside v).2
    bottom := ⟨rfl,rfl⟩
    top := ⟨rfl,rfl⟩
    separate := fun v eq => by
      have e := congrArg Complex.im eq
      rw [(ySides v).1,(ySides v).2] at e
      linarith [(pos v).1,(pos v).2]
    sideLevel := fun v => by rw [height _ (inside v).1,height _ (inside v).2,(xSides v).1,(xSides v).2]
    radius := L.radius
    wall := fun v => by
      rw [leftEq,rightEq]
      exact ⟨L.wall false _ (hx v),L.wall true _ (hx v)⟩
    disk := caps
    transverse := fun v => by
      rw [leftEq,rightEq]
      exact physical_strip_wall_transversality L data (hx v) }
  obtain ⟨a0,a1,b0,b1⟩ := height_strip_rectangle_sides hp p q pos
  obtain ⟨e,H,cl,perim,avoids,round,ending,seam⟩ := graph_rectangle_peripheral_loop A a0 a1 b0 b1
  refine ⟨{
    toPhysicalCylinderSections := S
    collar := H
    avoids := avoids
    base := 1
    turn := 2*(Real.pi:ℂ)*I
    base_ne := one_ne_zero
    turn_ne := ?_
    round := fun s => (round s).trans (one_mul _).symm
    seam := seam
    edge := e
    edgeClosed := cl
    trace := ?_ }⟩
  · exact mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  · intro s
    rcases perim s with v|v|u|u
    · exact Or.inl ⟨v,(ending s).trans (congrArg A (show e s=((e s).1,(0:unitInterval)) from Prod.ext rfl v))⟩
    · exact Or.inr (Or.inl ⟨v,(ending s).trans (congrArg A (show e s=((e s).1,(1:unitInterval)) from Prod.ext rfl v))⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨u,(ending s).trans (congrArg A (Prod.ext u rfl))⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨u,(ending s).trans (congrArg A (Prod.ext u rfl))⟩))

end TwoAxisHelicoid
